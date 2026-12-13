"""Clean build with an existing mathlib installation. Run with lake env python3 replay.py."""
import datetime
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import platform
import tempfile

def now():
    return datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def record(**data):
    print(json.dumps(data,sort_keys=True),flush=True)

def main():
    os.chdir(Path(__file__).resolve().parent)
    version=subprocess.check_output(["lean","--version"],text=True).strip()
    if "version 4.36.0" not in version:
        raise RuntimeError("Please install the pinned Lean toolchain.")
    release=re.search(r"version (4\.36\.0),.*commit ([0-9a-f]{40})",version)
    if not release or release[2]!="611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9":
        raise RuntimeError("Unexpected Lean revision")
    record(start_utc=now(),lean=release[1],lean_commit=release[2],python=platform.python_version(),mathlib=json.loads(Path("lake-manifest.json").read_text())["packages"][0]["rev"])
    inputs=["certificate.json","pivot.json","planes.py","verify.py","verify_tables.py","lake-manifest.json","lean-toolchain"]
    record(input_sha256={f:digest(Path(f)) for f in inputs})
    start=now()
    subprocess.run([sys.executable,"verify_tables.py"],check=True)
    subprocess.run([sys.executable,"verify.py"],check=True)
    record(independent_check="PASS",start_utc=start,end_utc=now())
    with tempfile.TemporaryDirectory() as build:
        env=os.environ.copy()
        env["LEAN_PATH"]=os.pathsep.join([build,env.get("LEAN_PATH","")])
        done=set()
        def visit(path):
            if path in done:
                return
            content=path.read_text(encoding="utf-8")
            imports=re.findall(r'^(?:public )?import (?:all )?([\w.]+)',content,re.M)
            for name in imports:
                if not name.startswith("Mathlib."):
                    visit(Path(name.replace(".","/")+".lean"))
            out=Path(build)/path.with_suffix(".olean")
            out.parent.mkdir(exist_ok=True,parents=True)
            start=now()
            args=["lean","-s65536","-j1","-DElab.async=false","-o",str(out),str(path)]
            task=subprocess.run(args,env=env,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
            if task.returncode:
                print(task.stdout,file=sys.stderr,end="",flush=True)
            record(file=path.as_posix(),sha256=digest(path),start_utc=start,end_utc=now(),returncode=task.returncode)
            task.check_returncode()
            if path.name=="Audit.lean":
                expected=["'C4aCapSet."+name+"' depends on axioms: [propext, Classical.choice, Quot.sound]"
                          for name in ("lower_v3","growth_v3","strict_v3","above_222967897")]
                if task.stdout.strip().splitlines()!=expected:
                    print(task.stdout,file=sys.stderr)
                    raise RuntimeError("Unexpected axiom report")
                for line in expected:
                    print(line,flush=True)
            done.add(path)
        visit(Path("Audit.lean"))
        if len(done)!=28 or done != set(Path(".").glob("*.lean")) | set(Path("CapSetLowerBound").glob("*.lean")):
            raise RuntimeError("Unexpected module count")
        record(completed_utc=now(),modules=len(done),result="PASS")

if __name__=="__main__":
    main()
