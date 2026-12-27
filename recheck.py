#!/usr/bin/env python3
"""Verify the proof-term route and optionally replay every checked local declaration."""
from pathlib import Path
import argparse
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time

import verify as v


def check(condition, message):
    if not condition:
        raise RuntimeError(message)


def replay_with_progress(command, log, total, rows, *, interval=60, **kwargs):
    """Display the last flushed record. Only the checks after exit determine success."""
    started = time.monotonic()
    with subprocess.Popen(command, **kwargs) as proc:
        try:
            while True:
                try:
                    proc.wait(timeout=interval)
                    return proc
                except subprocess.TimeoutExpired:
                    elapsed = int(time.monotonic() - started)
                    try:
                        data = log.read_bytes().rpartition(b"\n")[0]
                    except OSError:
                        v.report(f"Replay running for {elapsed}s. Log temporarily unavailable.")
                        continue
                    done = re.findall(rb"^REPLAY_MODULE (\S+) \d+\r?$", data, re.M)
                    count = sum(m.startswith(b"Narayana.Words.R") for m in done)
                    last = done[-1].decode("utf-8", "replace") if done else "(none yet)"
                    v.report(f"Replay {elapsed}s: {len(done)}/{total} modules, "
                             f"{count}/{rows} rows. Last completed: {last}")
        except BaseException:
            if proc.poll() is None:
                proc.kill()
            raise


def stable(run, record):
    for root in (v.ROOT, run / "src"):
        check(v.sources(root) == record["sources_sha256"], f"Source mismatch in {root}")
        check(v.configuration(root) == record["configuration_sha256"],
              f"Configuration mismatch in {root}")
    check(v.digest(run / "Audit.lean") == record["audit_sha256"], "Audit source mismatch")
    check(v.digest(run / "logs/Audit.log") == record["audit_log_sha256"], "Audit log mismatch")
    expected = record["objects_sha256_by_source"]
    actual = {p.relative_to(run / "obj").with_suffix(".lean").as_posix(): v.digest(p)
              for p in (run / "obj").rglob("*.olean")}
    check(set(expected) == set(record["sources_sha256"]), "Missing objects in the manifest")
    check(actual == expected, "Compiled objects do not match the audited build")
    check(set(record["root_axioms"]) == set(v.ROOTS), "Incomplete axiom audit")
    check(record["allowed_axioms"] == list(v.AXIOMS), "Unexpected axiom allowance")
    check(set(record["rows"]) == set(v.ROWS), "Incomplete row coverage")
    check(sum(record["theorems_by_module"].values()) == record["theorems_checked"],
          "Different total theorem count")
    check({v.module(n) for n in expected} == set(record["theorems_by_module"]),
          "Different module sets in audit and object records")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("run", type=Path, help="completed build directory with success.json")
    parser.add_argument("--direct", action="store_true", help="use the current Lean environment")
    parser.add_argument("--replay", action="store_true",
                        help="resubmit local proof terms, including the large kernel calculations")
    args = parser.parse_args()
    started = time.monotonic()
    run = args.run.resolve()
    path = run / "success.json"
    signature = v.digest(path)
    record = json.loads(path.read_text(encoding="utf-8"))
    stable(run, record)
    env, lean = v.environment(args.direct)
    env["LEAN_PATH"] = v.isolated_path(run / "obj", env.get("LEAN_PATH", ""))
    env["LEAN_SRC_PATH"] = v.isolated_path(run / "src", env.get("LEAN_SRC_PATH", ""))
    here = Path(tempfile.mkdtemp(prefix="extra-", dir=run))
    v.report(f"Additional checks: {here}")
    check(v.capture([lean, "--version"], here, env) == record["lean"], "Different Lean version")
    summary = {"success_sha256": signature, "lean": record["lean"], "files": {}}
    tools = ["Audit", "Reduction", "Coverage", "Trace"] + (["ReplayProof"] if args.replay else [])
    for name in tools:
        source = here / (name + ".lean")
        log = here / (name + ".log")
        original = run / "Audit.lean" if name == "Audit" else v.ROOT / "checks" / source.name
        shutil.copyfile(original, source)
        h = v.digest(source)
        flags = ["--run"] if name == "ReplayProof" else []
        v.report(f"Checking {source.name}. Full output in {log.name}")
        with log.open("wb") as f:
            command = [lean, "-j", "1", *flags, source.name]
            options = dict(cwd=here, env=env, stdout=f, stderr=subprocess.STDOUT,
                           creationflags=subprocess.BELOW_NORMAL_PRIORITY_CLASS
                           if os.name == "nt" else 0)
            if name == "ReplayProof":
                result = replay_with_progress(command, log, len(record["theorems_by_module"]),
                                              len(record["rows"]), **options)
            else:
                result = subprocess.run(command, **options)
        text = log.read_text(encoding="utf-8", errors="replace").strip()
        check(result.returncode == 0 and text, f"{name} failed\n{text[-1400:]}")
        check(not re.search(r"panic|exception|error:|warning:", text, re.IGNORECASE),
              f"Diagnostic reported, see {log.name}")
        check(h == v.digest(source) == v.digest(original),
              "Check source changed during the run")
        lines = text.splitlines()
        if name == "Audit":
            roots = {s.split()[1]: s.split(maxsplit=2)[2] for s in lines
                     if s.startswith("AUDIT_ROOT ")}
            counts = {s.split()[1]: int(s.split()[2]) for s in lines
                      if s.startswith("AUDIT_MODULE ")}
            check(roots == record["root_axioms"], "Different axiom results")
            check(counts == record["theorems_by_module"], "Different module counts")
            check(lines[-1] == f"AUDIT_OK {len(counts)} {sum(counts.values())} "
                  + record["theorem_axioms"], "Unexpected axiom audit summary")
        elif name in ("Reduction", "Coverage"):
            expected = {
                "Coverage": ("Coverage.new_total", "Coverage.old_total"),
                "Reduction": ("large_row", "large_strict", "complete_reduction",
                              "from_checked_and_Qin", "strict_from_checked_and_Qin")
            }[name]
            for theorem in expected:
                check(f"'Narayana.{theorem}' depends on axioms:" in text, f"Missing {theorem}")
            check("sorryAx" not in text and "Lean.trustCompiler" not in text
                  and "Lean.ofReduce" not in text, f"Unexpected dependency in {name}")
        elif name == "Trace":
            check(re.fullmatch(r"TRACE_OK \d+ distinct project declarations, "
                               r"\d+ theorem names, 107 row proofs\.", lines[-1]),
                  "Missing dependency trace summary")
        else:
            counts = {s.split()[1]: int(s.split()[2]) for s in lines
                      if s.startswith("REPLAY_MODULE ")}
            check(counts == record["theorems_by_module"], "Module or theorem count mismatch")
            repeats = sum(s.startswith("REPLAY_IDENTICAL ") for s in lines)
            skipped = sum(s.startswith("REPLAY_SKIP_NONPROOF ") for s in lines)
            check(all(s.endswith("._unsafe_rec") for s in lines
                      if s.startswith("REPLAY_SKIP_NONPROOF ")), "Unexpected skipped declaration")
            check(lines[-1] == f"REPLAY_OK {len(counts)} modules, {sum(counts.values())} "
                  f"theorem entries ({repeats} identical repeats), {skipped} "
                  "unsafe/partial non-proof declarations ignored.", "Replay incomplete")
        v.report(lines[-1])
        summary["files"][source.name] = h
        summary["files"][log.name] = v.digest(log)
        summary[name] = lines[-1]
    stable(run, record)
    check(v.digest(path) == signature, "Build record changed")
    summary["seconds"] = round(time.monotonic() - started, 2)
    v.save_json(here / "extra.json", summary)
    v.report(f"CHECKS_OK: {here / 'extra.json'}")


if __name__ == "__main__":
    for stream in (sys.stdout, sys.stderr):
        stream.reconfigure(errors="backslashreplace")
    try:
        main()
    except KeyboardInterrupt:
        sys.exit("Interrupted. The extra check has not finished.")
    except (OSError, RuntimeError, KeyError, ValueError) as error:
        sys.exit(f"FAILED: {error}")
