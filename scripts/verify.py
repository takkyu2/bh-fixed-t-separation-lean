"""Run the registered Lean proof and a verified con-ron replay in one pass."""
import argparse
import concurrent.futures
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
os.chdir(ROOT)
JOBS = int(os.environ["JOBS"])
AX = ["propext", "Classical.choice", "Quot.sound"]
REV = "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"
LICENSE = "cfc7749b96f63bd31c3c42b5c471bf756814053e847c10f3eb003417bc523d30"
LOG = ROOT / ".lake" / "audit"
LOG.mkdir(parents=True, exist_ok=True)
BASE = ROOT / "docs" / "verification"
BASE.mkdir(parents=True, exist_ok=True)


def require(ok, what):
    if not ok:
        raise RuntimeError(what)


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def read(path):
    return Path(path).read_text(encoding="utf-8")


def run(name, cmd, stdin=None):
    out = LOG / (name + ".log")
    print("running", name, flush=True)
    with out.open("wb") as f:
        p = subprocess.run(cmd, input=None if stdin is None else stdin.encode(),
                           stdout=f, stderr=subprocess.STDOUT)
    if p.returncode:
        raise RuntimeError(f"{name} exited {p.returncode}\n{read(out)[-2600:]}")
    print("accepted", name, flush=True)
    return read(out)


def checkout():
    total = 0
    files = []
    for parent, dirs, names in os.walk("."):
        dirs[:] = sorted(d for d in dirs if d not in (".lake", ".git", "__pycache__"))
        for name in sorted(names):
            if name in (".git", ".DS_Store"):
                continue
            p = Path(parent) / name
            require(not p.is_symlink(), str(p))
            total += p.stat().st_size
            if p.suffix == ".lean":
                files.append(p)
    require(total <= 500 * 2**20, "checkout size")
    require(sha(Path("LICENSE")) == LICENSE, "license")
    require(read("lean-toolchain").strip() == "leanprover/lean4:v4.36.0", "Lean version")
    pkg = next(p for p in json.loads(read("lake-manifest.json"))["packages"]
               if p["name"] == "mathlib")
    require(pkg["rev"] == REV and pkg["inputRev"] == "v4.36.0", "mathlib pin")
    require('rev = "v4.36.0"' in read("lakefile.toml"), "Lake requirement")
    peak = 0
    digest = hashlib.sha256()
    for p in sorted(files):
        code = read(p)
        lines = len(code.splitlines())
        require(lines <= 10000 and code.splitlines()[0].strip() == "module", str(p))
        peak = max(peak, lines)
        digest.update(f"{p} {sha(p)}\n".encode())
        require(not re.search(r'\b(native_decide|sorryAx|implemented_by|admit)\b', code), str(p))
        require(not re.search(r'^\s*(?:private\s+|public\s+)?(?:axiom|unsafe|opaque|extern)\b',
                              code, re.M), str(p))
        if p.name != "Challenge.lean":
            require(not re.search(r"\bsorry\b|^\s*(?:public +)?import +Challenge\b", code, re.M),
                    str(p))
        else:
            require(lines <= 1000 and p.stat().st_size <= 100 * 1024, "challenge size")
            require(re.findall(r"^(?:public +)?import +(\S+)", code, re.M) == ["Mathlib"],
                    "Challenge imports")
            require(len(re.findall(r"\bsorry\b", code)) == len(TARGETS), "challenge slots")
    data = dict(files=len(files), max_lines=peak, lean_sha256=digest.hexdigest(),
                challenge_bytes=Path("Challenge.lean").stat().st_size,
                challenge_lines=len(read("Challenge.lean").splitlines()),
                license_sha256=LICENSE, mathlib=REV, solution_holes=0)
    (LOG / "source.log").write_text(json.dumps(data, sort_keys=True, indent=2) + "\n")
    print("source audit passed", total, "bytes", flush=True)


def metadata():
    require(CFG == dict(challenge_module="Challenge", solution_module="Solution",
                        theorem_names=TARGETS, permitted_axioms=AX), "submitted comparator")
    for f in ("Challenge.lean", "Solution.lean"):
        names = ["Sweep." + s for s in re.findall(r"^theorem +(\S+)", read(f), re.M)]
        require(names == TARGETS and len(set(names)) == len(names) > 0, f)
    meta = json.loads(read("formalization.yaml"))
    sts = meta["status"]
    require(meta["version"] == "v0.4" and meta["project"]["license"] == "Apache-2.0", "registry")
    require(sts["axioms"] == AX and sts["sorry_count"] == sts["sorry_in_definitions"] == 0,
            "status")
    require(meta["alignment"]["targets"] == TARGETS ==
            [r["declaration"] for r in sts["main_results"]], "target mismatch")
    for result in sts["main_results"]:
        require(result["file"] == "Solution.lean" and result["sorry_count"] == 0
                and result["axioms"] == AX and result["comparator_config"] == "comparator.json",
                str(result))
    (LOG / "targets.log").write_text("".join(s + "\n" for s in TARGETS))


def toolchain():
    info = run("toolchain", ["lean", "--version"])
    require("version 4.36.0," in info, "Lean release")
    prefix = Path(subprocess.check_output(["lean", "--print-prefix"], text=True).strip())
    exe = prefix / "bin" / "con-ron"
    if not os.access(exe, os.X_OK):
        exe = Path("/opt/palomar/bin/con-ron")
    require(os.access(exe, os.X_OK), "missing con-ron")
    return exe


def build():
    out = run("build", ["lake", "build", "+Solution", "+Challenge"])
    require("Build completed successfully" in out, "build")
    for line in out.splitlines():
        if line.startswith("warning: "):
            require(line.startswith("warning: Challenge.lean:") and "sorry" in line, line)


# These synthesis theorems are verified dependencies of the registered cooling and winding proofs.
SUPPORT = ["Sweep.single_sweep", "Sweep.full_result", "Sweep.full_cooling",
           "Sweep.winding_profile"]


def axioms():
    declarations = TARGETS + SUPPORT
    text = "import Solution\nset_option pp.fullNames true\n"
    text += "".join("#print axioms " + s + "\n" for s in declarations)
    out = run("axioms", ["lake", "env", "lean", "-j1", "--stdin"], text)
    reports = re.findall(r"^'([^']+)' depends on axioms: \[([^\]]*)\]$", out, re.M)
    require([x for x, _ in reports] == declarations, "missing axiom reports")
    for x, values in reports:
        require(sorted(values.split(", ")) == sorted(AX), x + " axioms")


def compare(exe):
    args = [str(exe), "--jobs=2", "--verified"]
    with tempfile.TemporaryDirectory(dir=LOG, prefix="local-") as tmp:
        path = Path(tmp) / "comparator.json"
        path.write_text(json.dumps(dict(CFG, external_kernels={"con-ron": args})))
        out = run("comparator", ["lake", "comparator", "--config", str(path)])
    require(out.count("Running con-ron kernel on solution") == 1, "con-ron invocation")
    require("con-ron kernel accepts the solution" in out and
            "Lean default kernel accepts the solution" in out and
            re.search(r"con-ron: accepted [1-9][0-9]* declarations \(--verified\)", out),
            "verified kernel reports")
    kernel = out[out.index("Running con-ron kernel on solution"):]
    (LOG / "kernel.log").write_text(kernel)
    (LOG / "verdict.log").write_text(
        "Lean 4.36.0 kernel + con-ron --jobs=2 --verified\n"
        "lake comparator exit 0\n" + "".join("accepted " + s + "\n" for s in TARGETS))


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--record", action="store_true", help="store new baselines after success")
    record = parser.parse_args().record
    require(JOBS > 0, "VERIFY_JOBS must be positive")
    with concurrent.futures.ThreadPoolExecutor(max_workers=JOBS) as pool:
        pending = [pool.submit(f) for f in (build, checkout, metadata, toolchain)]
        exe = [f.result() for f in pending][-1]
        review = [pool.submit(compare, exe), pool.submit(axioms)]
        for f in review:
            f.result()
    for name in ("targets", "toolchain", "axioms", "kernel", "verdict"):
        data = (LOG / (name + ".log")).read_bytes()
        path = BASE / (name + ".log")
        if record:
            path.write_bytes(data)
        else:
            require(data == path.read_bytes(), str(path) + " mismatch")
    if record:
        (BASE / "source.log").write_bytes((LOG / "source.log").read_bytes())
    print("PASS", len(TARGETS), "theorems,", JOBS, "workers, one pass", flush=True)


CFG = json.loads(read("comparator.json"))
TARGETS = CFG["theorem_names"]
if __name__ == "__main__":
    main()
