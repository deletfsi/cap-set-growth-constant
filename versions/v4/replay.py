"""Run in the v3 Lake environment. Rebuild the complete v3 + v4 proof from sources."""
from pathlib import Path
import datetime
import hashlib
import json
import os
import re
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
BASE = HERE.parent / "v3"
STANDARD = "propext, Classical.choice, Quot.sound"
CHECKS = {
    "Audit": ["lower_v3", "growth_v3", "strict_v3", "above_222967897"],
    "AuditV4": ["Flag.safe_flag", "Flag.exact_count", "Flag.window_quality",
                "Flag.window", "Flag.fill_v4", "strict_v4", "lower_v4", "growth_v4"],
}

def clock():
    return datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")

def record(**items):
    print(json.dumps(items, sort_keys=True), flush=True)

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def check_report(name, report):
    expected = []
    for theorem in CHECKS[name]:
        axioms = "propext" if theorem == "Flag.exact_count" else STANDARD
        expected.append("'C4aCapSet." + theorem + "' depends on axioms: [" + axioms + "]")
    if report.strip().splitlines() != expected:
        raise RuntimeError("Unexpected axiom audit for " + name)
    print(report.strip(), flush=True)

def sources():
    files = list(BASE.glob("*.lean")) + list((BASE / "CapSetLowerBound").glob("*.lean"))
    files += list(HERE.glob("*.lean"))
    modules = {}
    for source in files:
        name = ".".join(source.relative_to(HERE.parent).with_suffix("").parts[1:])
        if name in modules:
            raise RuntimeError("Duplicate module " + name)
        modules[name] = source
    if len(modules) != 52:
        raise RuntimeError("Unexpected source set")
    return modules

def build(out):
    modules = sources()
    seen = set()
    env = os.environ.copy()
    paths = [str(Path(p).resolve()) for p in env.get("LEAN_PATH", "").split(os.pathsep) if p]
    env["LEAN_PATH"] = os.pathsep.join([str(out)] + paths)
    def visit(name):
        if name in seen:
            return
        path = modules[name]
        code = path.read_text(encoding="utf-8")
        for dep in re.findall(r"^(?:public )?import (?:all )?([\w.]+)", code, re.M):
            if not dep.startswith("Mathlib."):
                visit(dep)
        rel = Path(name.replace(".", "/") + ".lean")
        dest = out / rel.with_suffix(".olean")
        dest.parent.mkdir(parents=True, exist_ok=True)
        start = clock()
        task = subprocess.run(["lean", "-s65536", "-j1", "-DElab.async=false", "-o",
                               str(dest), str(rel)], env=env, cwd=BASE if path.is_relative_to(BASE) else HERE,
                              text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        record(start_utc=start, end_utc=clock(), file=path.relative_to(HERE.parent).as_posix(),
               sha256=digest(path), returncode=task.returncode)
        if task.returncode or "sorryAx" in task.stdout:
            print(task.stdout, file=sys.stderr)
            raise RuntimeError("Lean rejected " + name)
        if name in CHECKS:
            check_report(name, task.stdout)
        seen.add(name)
    visit("Audit")
    visit("AuditV4")
    if seen != set(modules):
        raise RuntimeError("Not all modules reached")
    record(completed_utc=clock(), modules=len(seen), result="PASS")

def main():
    version = subprocess.check_output(["lean", "--version"], text=True)
    rev = "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9"
    if "version 4.36.0" not in version or rev not in version:
        raise RuntimeError("Use the pinned Lean 4.36.0 toolchain")
    manifest = json.loads((BASE / "lake-manifest.json").read_text())
    mathlib = next(p["rev"] for p in manifest["packages"] if p["name"] == "mathlib")
    if mathlib != "fc4f59e577feb1a4956671bc04ac18aaaf8cd842":
        raise RuntimeError("Unexpected mathlib manifest")
    record(start_utc=clock(), lean_commit=rev, mathlib=mathlib)
    for path in [BASE/"verify_tables.py", BASE/"verify.py", BASE/"direct.py",
                 HERE/"second.py", HERE/"forward.py"]:
        subprocess.run([sys.executable, "-B", str(path)], cwd=path.parent, check=True)
    with tempfile.TemporaryDirectory() as work:
        build(Path(work))

if __name__ == "__main__":
    main()
