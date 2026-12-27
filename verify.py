#!/usr/bin/env python3
"""Rebuild the kernel-checked Narayana proofs. Python 3.10+, standard library only."""

import argparse
import concurrent.futures as futures
import graphlib
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import threading
import time


ROOT = Path(__file__).resolve().parent
ENTRY = "Narayana.lean"
CHUNKS = "Narayana/WordChunks.lean"
ROWS = {f"Narayana/Words/R{m:03d}.lean": m for m in range(1, 108)}
ROOTS = ("Narayana.conjecture1", "Narayana.strict_all", "Narayana.strict_original",
         "Narayana.factorial_statement", "Narayana.peak_positions", "Narayana.in_full",
         "Narayana.four_sevens", "Narayana.earlier_check")
AXIOMS = ("propext", "Classical.choice", "Quot.sound")
EXE = ".exe" if os.name == "nt" else ""


def report(message):
    print(message, flush=True)


def digest(path):
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(1024 * 1024), b""):
            h.update(chunk)
    return h.hexdigest()


def save_json(path, obj):
    tmp = path.with_suffix(".tmp")
    tmp.write_text(json.dumps(obj, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    tmp.replace(path)


def capture(cmd, cwd, env):
    p = subprocess.run(cmd, cwd=cwd, env=env, capture_output=True, encoding="utf-8")
    if p.returncode:
        # Never include a dump of environment variables in diagnostics.
        output = "" if cmd == ["lake", "env"] else p.stdout
        raise RuntimeError(f"{cmd} exited with {p.returncode}\n{output}{p.stderr}")
    return p.stdout.strip()


def environment(direct):
    env = os.environ.copy()
    if not direct:
        for key in ("LEAN_PATH", "LEAN_SRC_PATH"):
            env.pop(key, None)
        settings = capture(["lake", "env"], ROOT, env)
        for line in settings.splitlines():
            key, sep, value = line.partition("=")
            if sep and key in {"LEAN", "LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT",
                               "PATH", "LD_LIBRARY_PATH", "DYLD_LIBRARY_PATH"}:
                if value:
                    env[key] = value
                else:
                    env.pop(key, None)
        if not env.get("LEAN_PATH"):
            raise RuntimeError("lake env did not supply LEAN_PATH")

    driver = shutil.which("lean", path=env.get("PATH")) if direct else env.get("LEAN")
    prefix = Path(capture([driver or "lean", "--print-prefix"], ROOT, env)).resolve()
    lean = prefix / "bin" / ("lean" + EXE)
    if not lean.is_file():
        raise RuntimeError(f"Missing Lean executable {lean}")
    pin = (ROOT / "lean-toolchain").read_text(encoding="utf-8-sig").strip()
    version = capture([lean, "--short-version"], ROOT, env)
    if pin != "leanprover/lean4:v" + version:
        raise RuntimeError(f"Expected {pin}, found Lean {version}")
    env["LEAN_SYSROOT"] = str(prefix)
    env["LEAN_NUM_THREADS"] = "1"
    return env, lean


def isolated_path(first, inherited):
    """Exclude stale .olean files and previous project source trees."""
    paths = [str(first)]
    for entry in inherited.split(os.pathsep):
        if not entry:
            continue
        p = (ROOT / entry).resolve()
        if p in (ROOT, ROOT / ".lake/build/lib/lean"):
            continue
        if any((p / item).exists() for item in ("Narayana", ENTRY, "Narayana.olean")):
            continue
        if p.is_dir():
            paths.append(str(p))
    return os.pathsep.join(paths)


def sources(root):
    files = list(root.glob("*.lean")) + list((root / "Narayana").rglob("*.lean"))
    return {p.relative_to(root).as_posix(): digest(p) for p in sorted(files)}


def configuration(root):
    names = ("verify.py", "lean-toolchain", "lakefile.toml", "lake-manifest.json")
    return {n: digest(root / n) for n in names if (root / n).is_file()}


def module(name):
    parts = Path(name).with_suffix("").parts
    if any(not re.fullmatch(r"[A-Za-z_][A-Za-z_0-9]*", part) for part in parts):
        raise ValueError(f"Unexpected project module path {name!r}")
    return ".".join(parts)


def require_sources(files):
    missing = {ENTRY, CHUNKS, *ROWS} - files.keys()
    if missing:
        raise RuntimeError(f"Missing required sources: {sorted(missing)}")
    unexpected = sorted(n for n in files if
                        (re.fullmatch(r"Narayana/Words/R[0-9]+\.lean", n) and n not in ROWS)
                        or n == "Narayana/PartitionRun.lean"
                        or n.startswith("Narayana/Certificates/Part"))
    if unexpected:
        raise RuntimeError(f"Unexpected calculation modules: {unexpected}")
    for name in files:
        module(name)  # Validate names before embedding them in the audit file.


def name_array(values):
    return "#[" + ",\n    ".join("`" + value for value in values) + "]"


def audit_source(files, reachable):
    """Inspect kernel declarations from a separate import, including private proofs."""
    # Explicitly import any unused local modules so that they cannot escape the audit.
    isolated = sorted(files.keys() - reachable)
    imports = [f"import {module(n)}" for n in [ENTRY, *isolated]]
    imports.extend(["import Lean.Util.CollectAxioms", "import Lean.Elab.BuiltinEvalCommand"])
    rows = [f"example : Narayana.Word.series {m} 1 = true := Narayana.Word.checked{m}"
            for m in ROWS.values()]
    expected = name_array(module(n) for n in sorted(files))
    outside = name_array(module(n) for n in isolated)
    owners = "#[" + ",\n    ".join(f"(`{module(n)}, `Narayana.Word.checked{m})"
                                   for n, m in ROWS.items()) + "]"
    body = r"""
example : Narayana.Conjecture1 := Narayana.conjecture1
example : ∀ m, 1 ≤ m → Narayana.StrictAt m := Narayana.strict_all
example : Narayana.StrictStatement := Narayana.strict_original
example : Narayana.FactorialStatement := Narayana.factorial_statement
example : Narayana.PeakStatement := Narayana.peak_positions
example : Narayana.Check.batch 1 239 = true := Narayana.earlier_check

open Lean

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let modules : Array Name := @MODULES@
  let outside : Array Name := @OUTSIDE@
  let owners : Array (Name × Name) := @OWNERS@
  let roots : Array Name := @ROOTS@
  let allowed : Array Name := @ALLOWED@
  let mut found : NameSet := {}
  let mut seen : CollectAxioms.State := {}
  let mut nModules := 0
  let mut nTheorems := 0
  for (modName, data) in env.header.moduleNames.zip env.header.moduleData do
    unless modules.contains modName do
      if Name.isPrefixOf `Narayana modName then
        throwError "Unexpected project module {modName}"
      continue
    nModules := nModules + 1
    let mut count := 0
    let mut rowFound := false
    let owner := owners.find? (fun p => p.1 == modName)
    for ci in data.constants do
      match ci with
      | .axiomInfo a => throwError "Local axiom {a.name} in {modName}"
      | .thmInfo t =>
        unless (env.checked.get.find? t.name).isSome do
          throwError "Missing checked theorem {t.name}"
        let (_, next) := ((CollectAxioms.collect t.name).run env).run seen
        seen := next
        for ax in seen.axioms do
          unless allowed.contains ax do
            throwError "Forbidden axiom {ax} in theorem {t.name} of {modName}"
        if roots.contains t.name && !outside.contains modName then
          found := found.insert t.name
        if let some (_, claim) := owner then
          if t.name == claim then rowFound := true
        count := count + 1
      | _ => pure ()
    if owner.isSome && !rowFound then
      throwError "The row theorem is absent from {modName}"
    nTheorems := nTheorems + count
    logInfo m!"AUDIT_MODULE {modName} {count}"
  unless nModules == modules.size do
    throwError "Audited {nModules} modules, expected {modules.size}"
  for root in roots do
    unless found.contains root do
      throwError "The root import is missing theorem {root}"
    let deps ← collectAxioms root
    for ax in deps do
      unless allowed.contains ax do
        throwError "Forbidden axiom {ax} in {root}"
    logInfo m!"AUDIT_ROOT {root} {deps.qsort Name.lt |>.toList}"
  logInfo m!"AUDIT_OK {nModules} {nTheorems} {seen.axioms.qsort Name.lt |>.toList}"
"""
    return ("\n".join(imports) + "\n\n" + "\n".join(rows) + "\n" +
            body.replace("@MODULES@", expected).replace("@OUTSIDE@", outside)
                .replace("@OWNERS@", owners).replace("@ROOTS@", name_array(ROOTS))
                .replace("@ALLOWED@", name_array(AXIOMS)))


class Build:
    def __init__(self, args):
        self.env, self.lean = environment(args.direct)
        self.config = configuration(ROOT)
        self.files = sources(ROOT)
        require_sources(self.files)
        cache = args.cache.resolve()
        if cache.is_relative_to((ROOT / "Narayana").resolve()):
            raise RuntimeError("Place --cache outside the Narayana source tree")
        cache.mkdir(parents=True, exist_ok=True)
        self.run = Path(tempfile.mkdtemp(prefix="run-", dir=cache))
        self.src, self.obj, self.logs = (self.run / d for d in ("src", "obj", "logs"))
        self.stop = threading.Event()
        self.objects = {}
        report(f"Fresh build directory: {self.run}")
        self.logs.mkdir()
        self.obj.mkdir()
        for name, expected in (self.files | self.config).items():
            copy = self.src / name
            copy.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(ROOT / name, copy)
            if digest(copy) != expected:
                raise RuntimeError(f"Source changed during snapshot: {name}")
        for key, first in (("LEAN_PATH", self.obj), ("LEAN_SRC_PATH", self.src)):
            self.env[key] = isolated_path(first, self.env.get(key, ""))
        self.version = capture([self.lean, "--version"], self.src, self.env)
        report(self.version)

    def dependencies(self):
        # Resolve imports with Lean, including its handling of comments.
        index = {(self.src / name).resolve(): name for name in self.files}
        graph = {}
        for name in self.files:
            deps = capture([self.lean, "--src-deps", name], self.src, self.env)
            paths = {(self.src / line).resolve() for line in deps.splitlines() if line}
            graph[name] = {index[p] for p in paths if p in index}
        order = list(graphlib.TopologicalSorter(graph).static_order())
        self.reachable = {ENTRY}
        for name in reversed(order):
            if name in self.reachable:
                self.reachable.update(graph[name])
        missing = ROWS.keys() - self.reachable
        if missing:
            raise RuntimeError(f"Rows not imported by {ENTRY}: {sorted(missing)}")
        for name in ROWS:
            if CHUNKS not in graph[name]:
                raise RuntimeError(f"{name} does not directly import {CHUNKS}")
            code = (self.src / name).read_text(encoding="utf-8")
            if not re.search(r"\bdecide\s+\+kernel\b", code):
                raise RuntimeError(f"Missing kernel calculation in {name}")
        save_json(self.run / "plan.json", {
            "lean": self.version,
            "imports": {n: sorted(deps) for n, deps in graph.items()},
            "entry_closure": sorted(self.reachable),
            "rows": sorted(ROWS),
        })
        report(f"Sources: {len(graph)}. Entry closure: {len(self.reachable)}. "
               f"Row modules: {len(ROWS)}.")
        return graph

    def invoke(self, name, cmd, cwd, log):
        if self.stop.is_set():
            raise RuntimeError("Build stopped")
        try:
            with log.open("wb") as stream, subprocess.Popen(
                cmd, cwd=cwd, env=self.env, stdout=stream, stderr=subprocess.STDOUT,
                creationflags=subprocess.BELOW_NORMAL_PRIORITY_CLASS if os.name == "nt" else 0
            ) as p:
                try:
                    while p.poll() is None:
                        try:
                            p.wait(timeout=1)
                        except subprocess.TimeoutExpired:
                            if self.stop.is_set():
                                raise RuntimeError("Build stopped")
                except BaseException:
                    if p.poll() is None:
                        p.kill()  # only this child's unfinished command
                    raise
                if p.returncode:
                    raise RuntimeError(f"Lean exited with code {p.returncode}")
            output = log.read_text(encoding="utf-8", errors="replace").strip()
            if "declaration uses 'sorry'" in output:
                raise RuntimeError("Lean reported a sorry")
            return output
        except (RuntimeError, OSError) as error:
            tail = log.read_text(encoding="utf-8", errors="replace")[-4000:] if log.exists() else ""
            raise RuntimeError(f"{name}: {error}\nLog: {log}\n{tail}") from error

    def compile(self, name):
        output = (self.obj / name).with_suffix(".olean")
        output.parent.mkdir(parents=True, exist_ok=True)
        log = self.logs / (name.replace("/", ".") + ".log")
        messages = self.invoke(name, [self.lean, "-j", "1", "-o", output, name], self.src, log)
        if not output.is_file():
            raise RuntimeError(f"No object produced for {name}")
        return messages, digest(output)

    def build(self, graph, jobs):
        todo = graphlib.TopologicalSorter(graph)
        todo.prepare()
        ready, running = set(), {}
        with futures.ThreadPoolExecutor(max_workers=jobs) as pool:
            try:
                while todo.is_active():
                    ready.update(todo.get_ready())
                    while ready and len(running) < jobs:
                        # Start the longest rows early. Keep other proofs moving as well.
                        busy = any(n not in ROWS for n, _ in running.values())
                        # Pair an expensive row with a small one when possible.
                        # Each early companion needs much less peak memory.
                        heavy = any(ROWS.get(n, 0) > 70 for n, _ in running.values())

                        def priority(n):
                            if n in ("Narayana/Word.lean", CHUNKS):
                                return (0, 0, n)
                            if n in ROWS:
                                if heavy and ROWS[n] <= 70:
                                    return (2, ROWS[n] - 200, n)
                                return (2, -ROWS[n], n)
                            return (3 if busy else 1, 0, n)

                        name = min(ready, key=priority)
                        ready.remove(name)
                        report(f"START {name}")
                        running[pool.submit(self.compile, name)] = name, time.monotonic()
                    done, _ = futures.wait(running, return_when=futures.FIRST_COMPLETED)
                    for task in done:
                        name, start = running.pop(task)
                        output, self.objects[name] = task.result()
                        if output:
                            report(output)
                        elapsed = time.monotonic() - start
                        report(f"OK {len(self.objects)}/{len(graph)} {name} ({elapsed:.1f}s)")
                        todo.done(name)
            except BaseException:
                self.stop.set()
                raise

    def stable(self):
        if any(sources(p) != self.files or configuration(p) != self.config for p in (ROOT, self.src)):
            raise RuntimeError("Inputs changed during verification. Run again on stable inputs.")
        for name, expected in self.objects.items():
            obj = (self.obj / name).with_suffix(".olean")
            if not obj.is_file() or digest(obj) != expected:
                raise RuntimeError(f"Missing or modified object for {name}")

    def finish(self):
        if self.objects.keys() != self.files.keys():
            raise RuntimeError("The build is incomplete")
        self.stable()
        path, log = self.run / "Audit.lean", self.logs / "Audit.log"
        path.write_text(audit_source(self.files, self.reachable), encoding="utf-8")
        audit_hash = digest(path)
        report("AUDIT Importing the new objects in a separate Lean process.")
        text = self.invoke("Audit", [self.lean, "-j", "1", path.name], self.run, log)
        module_counts = {}
        roots = {}
        summary = None
        for line in text.splitlines():
            if line.startswith("AUDIT_MODULE "):
                _, mod, count = line.split()
                module_counts[mod] = int(count)
            elif line.startswith("AUDIT_ROOT "):
                _, name, deps = line.split(maxsplit=2)
                roots[name] = deps
                report(line)
            elif line.startswith("AUDIT_OK "):
                _, count, theorems, union = line.split(maxsplit=3)
                summary = (int(count), int(theorems), union)
                report(line)
        if (module_counts.keys() != {module(n) for n in self.files} or
                roots.keys() != set(ROOTS) or summary is None or
                summary[:2] != (len(self.files), sum(module_counts.values()))):
            raise RuntimeError(f"Incomplete Lean audit. See {log}")
        if digest(path) != audit_hash:
            raise RuntimeError("Audit source changed during verification")
        self.stable()
        record = {
            "lean": self.version,
            "sources_sha256": self.files,
            "configuration_sha256": self.config,
            "objects_sha256_by_source": self.objects,
            "rows": sorted(ROWS),
            "allowed_axioms": list(AXIOMS),
            "theorems_by_module": module_counts,
            "theorems_checked": summary[1],
            "theorem_axioms": summary[2],
            "root_axioms": roots,
            "audit_sha256": audit_hash,
            "audit_log_sha256": digest(log),
        }
        manifest = self.run / "success.json"
        save_json(manifest, record)
        report(f"SUCCESS: {len(self.files)} modules, {summary[1]} theorems. Record: {manifest}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=2, help="maximum concurrent Lean processes")
    parser.add_argument("--direct", action="store_true", help="use the current Lean environment")
    parser.add_argument("--cache", type=Path, default=ROOT / ".verify",
                        help="parent of a new isolated directory for every run")
    parser.add_argument("--plan", action="store_true", help="only check inputs and imports")
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    build = Build(args)
    graph = build.dependencies()
    if args.plan:
        build.stable()
        report("PLAN ONLY: inputs and imports checked. No proof was checked.")
        return
    report(f"Building with up to {args.jobs} Lean processes.")
    build.build(graph, args.jobs)
    build.finish()


if __name__ == "__main__":
    for stream in (sys.stdout, sys.stderr):
        stream.reconfigure(errors="backslashreplace")
    try:
        main()
    except KeyboardInterrupt:
        sys.exit("Interrupted. This run has no completed verification.")
    except (OSError, RuntimeError, ValueError) as error:
        sys.exit(f"FAILED: {error}")
