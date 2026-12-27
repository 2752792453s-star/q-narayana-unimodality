#!/usr/bin/env python3
"""Check a published snapshot and its archived evidence without running Lean."""
from __future__ import annotations

import csv
import hashlib
import json
import re
import sys
from pathlib import Path, PurePosixPath

ROOT = Path(__file__).resolve().parent
EVIDENCE = ROOT / "evidence"


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def read(path):
    return path.read_text(encoding="utf-8")


def record(name):
    return json.loads(read(EVIDENCE / name))


def check_files():
    index = {}
    for line in read(ROOT / "SHA256SUMS").splitlines():
        value, name = line.split("  ", 1)
        rel = PurePosixPath(name)
        item = (ROOT / rel).resolve()
        require(item.is_relative_to(ROOT) and not rel.is_absolute()
                and ".." not in rel.parts and "\\" not in name
                and name == rel.as_posix() and name not in index, f"Invalid path {name}")
        require(item.is_file() and sha(item) == value, f"Missing or changed file {name}")
        index[name] = value
    required = {"PROVENANCE.md", "Narayana.lean", "verify.py", "recheck.py", "lake-manifest.json",
                "evidence/success.json", "evidence/ReplayProof.log", "docs/paper.pdf",
                "docs/paper.html", "docs/guide.html", "reproduction/audit_integer.py"}
    require(required <= index.keys(), "The file index is incomplete")
    print(f"FILES_OK  {len(index)} archived files")
    return index


def check_evidence(index):
    build = record("success.json")
    first = record("first/result.json")
    extra = record("extra.json")
    replay = record("replayed.json")
    sources = build["sources_sha256"]
    names = {p.relative_to(ROOT).as_posix() for p in (ROOT / "Narayana").rglob("*.lean")}
    names.update(p.name for p in ROOT.glob("*.lean"))
    require(len(sources) == 234 and set(sources) == names, "Unexpected proof sources")
    for n, h in {**sources, **build["configuration_sha256"]}.items():
        require(index.get(n) == h, f"Archived build input differs at {n}")
    lock = json.loads(read(ROOT / "lake-manifest.json"))
    expected = record("environment.json")["dependency_revisions"]
    expected["mathlib"] = "f897ebcf72cd16f89ab4577d0c826cd14afaafc7"
    require({p["name"]: p["rev"] for p in lock["packages"]} == expected, "Dependency pins differ")
    require(build["allowed_axioms"] == ["propext", "Classical.choice", "Quot.sound"],
            "Unexpected axioms in the record")
    require(build["root_axioms"]["Narayana.in_full"] == "[propext, Classical.choice, Quot.sound]",
            "Unexpected axioms for in_full")
    require(sha(EVIDENCE / "Audit.lean") == build["audit_sha256"], "Audit program differs")
    require(sha(EVIDENCE / "Audit.log") == build["audit_log_sha256"], "Audit log differs")
    require(sha(EVIDENCE / "success.json") == extra["success_sha256"], "Build record differs")
    for name, value in extra["files"].items():
        folder = "checks" if name.endswith(".lean") and name != "Audit.lean" else "evidence"
        require(index.get(folder + "/" + name) == value, f"Additional check differs at {name}")
    require(build["objects_sha256_by_source"] == first["objects_sha256_by_source"]
            == replay["objects_sha256_by_source"], "Object hashes changed between runs")
    require(set(build["objects_sha256_by_source"]) == names, "Object list differs")
    require(replay["exit_code"] == 0 and replay["replay_sha256"] == index["checks/ReplayProof.lean"]
            and replay["log_sha256"] == index["evidence/ReplayProof.log"], "Replay record differs")
    lines = read(EVIDENCE / "ReplayProof.log").splitlines()
    entries = [s.split() for s in lines if s.startswith("REPLAY_MODULE ")]
    counts = {m: int(n) for _, m, n in entries}
    require(len(entries) == len(counts) == 234 and sum(counts.values()) == 8033
            and counts == replay["theorems_by_module"] == build["theorems_by_module"],
            "Replay and audit disagree")
    require(lines[-1] == replay["summary"] and lines[-1].startswith("REPLAY_OK "), "Replay incomplete")
    trace = read(EVIDENCE / "Trace.log").splitlines()
    require(trace[-1] == extra["Trace"] and trace[-1].endswith("107 row proofs.")
            and "TRACE_UNUSED Narayana.QinRange" in trace, "Dependency trace differs")
    print("RECORDS_OK  234 modules, 8033 theorem entries, 107 row proofs")


def check_counts():
    totals = [0, 0, 0]
    with (EVIDENCE / "first/rows.csv").open(encoding="utf-8", newline="") as f:
        rows = list(csv.DictReader(f))
    require(len(rows) == 107, "Incomplete row data")
    for m, row in enumerate(rows, 1):
        a_max = max(63, m - 1)
        triples = a_max * (a_max + 1) // 2
        steps = sum(a * (m * m // 2) + a * a * (a + 1) // 2 for a in range(1, a_max + 1))
        actual = [int(row[k]) for k in ("m", "a_max", "triples", "adjacent_comparisons", "exit_code")]
        require(actual == [m, a_max, triples, steps, 0], f"Coverage mismatch at m={m}")
        totals = [x + y for x, y in zip(totals, (a_max, triples, steps))]
    require(totals == [7687, 289500, 1206078026], "Total coverage differs")
    print("COUNTS_OK  289500 triples, 1206078026 adjacent comparisons")


def check_article(sources):
    page = read(ROOT / "docs/paper.html")
    block = re.search(r'<script type="application/json" id="lean-src">(.*?)</script>', page, re.S)
    require(block is not None, "No embedded proof sources")
    material = json.loads(block.group(1))
    digests = {n: hashlib.sha256(s.encode()).hexdigest() for n, s in material["sources"].items()}
    require(digests == sources, "Embedded source mismatch")
    require(material["references"] == json.loads(read(ROOT / "manuscript/references.json")),
            "Article source map differs")
    print("ARTICLE_OK  embedded sources match the formal project")


def main():
    check_evidence(check_files())
    check_counts()
    check_article(record("success.json")["sources_sha256"])
    print("SNAPSHOT_OK  This compared files and records only. Run verify.py to check the proofs.")


if __name__ == "__main__":
    try:
        main()
    except (OSError, KeyError, ValueError, IndexError, TypeError) as error:
        sys.exit(f"FAILED: {error}")
