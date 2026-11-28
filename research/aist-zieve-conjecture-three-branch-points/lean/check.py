"""Generate and kernel-check the 874 degree-32 permutation certificates."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import time

from generate import generate_all, load_input

ROOT = Path(__file__).resolve().parent
MATHLIB = "0df444a360eaa60ab8c11dca51a86af692955474"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--input", type=Path, required=True, help="Published witnesses.tsv or equivalent degree-32 JSON")
    parser.add_argument("--project", type=Path, default=ROOT, help="Lake project with the pinned mathlib cache")
    parser.add_argument("--build", type=Path, default=ROOT/"build-witnesses", help="Generated files and logs")
    parser.add_argument("--jobs", type=int, default=1, help="Independent Lean batch processes; each uses RAM")
    parser.add_argument("--lake", default="lake", help="Lake executable on PATH or its absolute path")
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    project, output = args.project.resolve(), args.build.resolve()
    if output == ROOT or output == project:
        parser.error("--build must be a distinct directory")
    manifest = json.loads((project/"lake-manifest.json").read_text(encoding="utf-8"))
    package = next((p for p in manifest["packages"] if p["name"]=="mathlib"),None)
    if package is None or package["rev"] != MATHLIB:
        raise ValueError(f"Expected mathlib commit {MATHLIB} in {project}/lake-manifest.json")
    probe = "import json,os,shutil; print(json.dumps([shutil.which('lean'),os.getenv('LEAN_PATH','')]))"
    info = subprocess.check_output([args.lake,"env",sys.executable,"-c",probe],cwd=project,text=True)
    lean, lean_path = json.loads(info)
    if not lean:
        raise RuntimeError("Lake did not expose a Lean executable")
    env = os.environ.copy()
    env["LEAN_PATH"] = os.pathsep.join([str(output)] + [
        str((project/p).resolve()) for p in lean_path.split(os.pathsep) if p])
    version = subprocess.check_output([lean,"--version"],cwd=project,env=env,text=True).strip()
    print(version,flush=True)
    if "version 4.33.1," not in version:
        raise ValueError("This certificate was checked with Lean 4.33.1")
    rows = load_input(args.input.resolve())
    generate_all(rows,50,output)
    for name in ["Verifier","Enumeration","Normalization"]:
        shutil.copyfile(ROOT/(name+".lean"),output/(name+".lean"))
    def compile_module(name):
        started=time.monotonic()
        log=output/(name+".log")
        with log.open("w",encoding="utf-8") as f:
            p=subprocess.run([lean,"-o",name+".olean",name+".lean"],cwd=output,env=env,stdout=f,stderr=f)
        if p.returncode:
            sys.stderr.write(log.read_text(encoding="utf-8",errors="replace"))
            raise RuntimeError(f"{name} did not compile (see {log})")
        print(f"{name}: checked ({time.monotonic()-started:.1f}s)",flush=True)
    for name in ["Verifier","Enumeration","Normalization"]:
        compile_module(name)
    batches=[f"Batch{i:02d}" for i in range(18)]
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        list(pool.map(compile_module,batches))
    compile_module("AllWitnesses")
    theorems=["three_branch_degree32","degree32_realization","number_of_distinct_passports"]
    (output/"Audit.lean").write_text("import AllWitnesses\n"+"".join(
        f"#print axioms Zieve32.{th}\n" for th in theorems),encoding="utf-8")
    result=subprocess.run([lean,"Audit.lean"],cwd=output,env=env,stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT,encoding="utf-8",check=True)
    (output/"axioms.log").write_text(result.stdout,encoding="utf-8")
    print(result.stdout.strip())
    for th in theorems:
        needle=f"'Zieve32.{th}'"
        if needle+" does not depend on any axioms" in result.stdout:
            continue
        match=re.search(re.escape(needle)+r"\s+depends on axioms:\s*\[([^\]]*)\]",result.stdout)
        if not match or not {s.strip() for s in match[1].split(",")} <= ALLOWED:
            raise ValueError(f"Unexpected axiom report for {th}")
    print("Verified 874 admissible degree-32 passports with first two orders 2 and 3.")

if __name__ == "__main__":
    main()
