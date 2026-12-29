#!/usr/bin/env python3
"""Offline integrity, metadata, source, reachability, and manifest audit.

Does not invoke Lean or touch .lake/. Run from the repository root:
  python3 -B scripts/check.py --manifest
"""

import hashlib
import json
import os
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
os.chdir(ROOT)

AX = ["propext", "Classical.choice", "Quot.sound"]
PERSON = dict(name="Kou Misaki", github="takkyu2", orcid="0009-0002-7439-7066")
LICENSE_SHA = "cfc7749b96f63bd31c3c42b5c471bf756814053e847c10f3eb003417bc523d30"
MATHLIB_REV = "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"
INVARIANT_NONCOMMENT_SHA = "6929ca5ce788415d6dace7831eb36140998ace5e99cbebd6d7a0c87446b5adbc"

TARGETS = [
    "Sweep.canonical",
    "Sweep.response",
    "Sweep.exchange_mass",
    "Sweep.weak_phase",
    "Sweep.strong_phase",
    "Sweep.logarithmic",
    "Sweep.three_phases",
    "Sweep.individual_winding",
    "Sweep.finite_cycles",
    "Sweep.short_winding",
    "Sweep.opposite_winding",
    "Sweep.fixed_temperature",
    "Sweep.normal_intervals",
    "Sweep.common_mass",
    "Sweep.logarithmic_mass",
    "Sweep.cooling",
    "Sweep.ideal_endpoint",
    "Sweep.macroscopic_winding",
    "Sweep.winding_probability",
    "Sweep.ordinary_mass",
    "Sweep.moving_cutoff",
    "Sweep.strong_concentration",
    "Sweep.moving_concentration",
    "Sweep.pair_half_bound",
    "Sweep.pair_limit",
    "Sweep.successor_limit",
    "Sweep.ranked_limit",
    "Sweep.ordinary_separation",
    "Sweep.leg_moment",
    "Sweep.subballistic_winding",
    "Sweep.cycle_length_law",
    "Sweep.nonanalytic_edges",
    "Sweep.current_bound",
    "Sweep.current_laplace",
    "Sweep.winding_exponent",
    "Sweep.winding_square",
    "Sweep.winding_localization",
    "Sweep.winding_linear",
    "Sweep.winding_limit",
]

SUPPORT = list(map(Path, (
    ".github/workflows/palomar-preflight.yml",
    "CITATION.cff",
    "LICENSE",
    "comparator.json",
    "formalization.yaml",
    "lake-manifest.json",
    "lakefile.toml",
    "lean-toolchain",
    "scripts/check.py",
    "scripts/geodesic.py",
    "scripts/verify.py",
    "scripts/verify.sh",
)))

BAN = re.compile(r"\b(native_decide|sorryAx|implemented_by|admit)\b")
DECL_BAN = re.compile(r"^\s*(?:private\s+|public\s+)?(?:axiom|unsafe|opaque|extern)\b", re.M)
COMPILED = {".olean", ".ilean", ".so", ".pyc", ".dylib", ".ir", ".a", ".o", ".ndjson", ".trace"}


def require(ok, msg):
    if not ok:
        raise SystemExit(msg)


def read(path):
    return Path(path).read_text(encoding="utf-8")


def digest(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def strip_lean_comments(s: str) -> str:
    out = []
    i = 0
    n = len(s)
    depth = 0
    in_str = False
    while i < n:
        if depth > 0:
            if s[i:i + 2] == "/-":
                depth += 1
                i += 2
            elif s[i:i + 2] == "-/":
                depth -= 1
                i += 2
            else:
                i += 1
        elif in_str:
            out.append(s[i])
            if s[i] == "\\" and i + 1 < n:
                out.append(s[i + 1])
                i += 2
            elif s[i] == '"':
                in_str = False
                i += 1
            else:
                i += 1
        else:
            if s[i:i + 2] == "/-":
                depth = 1
                i += 2
            elif s[i:i + 2] == "--":
                while i < n and s[i] != "\n":
                    i += 1
            elif s[i] == '"':
                in_str = True
                out.append(s[i])
                i += 1
            else:
                out.append(s[i])
                i += 1
    require(depth == 0 and not in_str, "Unclosed comment or string in Lean source")
    return "".join(out)


def load_json(path):
    def unique(pairs):
        obj = dict(pairs)
        require(len(obj) == len(pairs), f"Duplicate JSON key in {path}")
        return obj
    return json.loads(read(path), object_pairs_hook=unique)


def manifest(files):
    return "".join(
        f"{digest(p.read_bytes())}  {p.as_posix()}\n"
        for p in sorted(files, key=lambda p: p.as_posix())
    )


def noncomment_manifest(lean_files):
    return "".join(
        f"{digest(strip_lean_comments(read(p)).encode('utf-8'))}  {p.as_posix()}\n"
        for p in sorted(lean_files, key=lambda p: p.as_posix())
    )


def release_files():
    for folder, dirs, names in os.walk("."):
        dirs[:] = sorted(d for d in dirs if d not in (".lake", ".git", "__pycache__"))
        for d in dirs:
            require(not Path(folder, d).is_symlink(), f"Directory symlink at {folder}/{d}")
        for name in sorted(names):
            if name in (".git", ".DS_Store"):
                continue
            p = Path(folder, name)
            require(
                p.is_file() and not p.is_symlink() and p.suffix not in COMPILED,
                f"Unexpected file type at {p}",
            )
            require(
                not p.read_bytes().startswith(b"version https://git-lfs.github.com/spec/v1"),
                f"LFS pointer at {p}",
            )
            yield p


def audit():
    cfg = load_json("comparator.json")
    require(
        cfg == dict(
            challenge_module="Challenge",
            solution_module="Solution",
            theorem_names=TARGETS,
            permitted_axioms=AX,
        ),
        "Unexpected comparator.json configuration",
    )
    meta = load_json("formalization.yaml")
    project = meta["project"]
    require(
        meta["version"] == "v0.4"
        and project["license"] == "Apache-2.0"
        and project["authors"] == [PERSON]
        and project["responsible_maintainers"] == [PERSON]
        and 0 < len(project["name"]) <= 300
        and 0 < len(project["description"]) <= 10000,
        "Unexpected project metadata in formalization.yaml",
    )
    digits = PERSON["orcid"].replace("-", "")
    v = 0
    for ch in digits[:-1]:
        v = 2 * (v + int(ch)) % 11
    require((v + int(digits[-1])) % 11 == 1, "Invalid ORCID check digit")
    require(meta["repository"] == {"role": "substantive-development"}, "Unexpected repository role")
    sources = meta["sources"]
    require(
        len(sources) >= 10
        and all(s.get("type") != "original-proof" for s in sources)
        and sum(1 for s in sources if s.get("relationship") == "adapts") == 3
        and all(
            s.get("title") and s.get("location") and s.get("authors")
            and all(isinstance(a, dict) and a.get("name") for a in s["authors"])
            for s in sources
        ),
        "Unexpected sources metadata in formalization.yaml",
    )
    require(
        meta["classification"] == dict(
            arxiv=["math-ph", "cond-mat.quant-gas", "cond-mat.stat-mech"],
            msc2020=["82B10", "82B20", "82B41"],
        )
        and meta["alignment"] == {"targets": TARGETS}
        and meta["status"]["sorry_count"] == 0
        and meta["status"]["sorry_in_definitions"] == 0
        and meta["status"]["axioms"] == AX
        and [r["declaration"] for r in meta["status"]["main_results"]] == TARGETS
        and all(
            r["file"] == "Solution.lean" and r["sorry_count"] == 0
            and r["axioms"] == AX and r["comparator_config"] == "comparator.json"
            for r in meta["status"]["main_results"]
        ),
        "Metadata alignment/status mismatch",
    )
    cff = read("CITATION.cff")
    require(
        f'title: "{project["name"]} (Lean 4 Formalization)"' in cff
        and 'affiliation: "Sakana AI"' in cff
        and 'repository-code: "https://github.com/takkyu2/bh-fixed-t-separation-lean"' in cff
        and "license: Apache-2.0" in cff
        and f'https://orcid.org/{PERSON["orcid"]}' in cff,
        "CITATION.cff mismatch",
    )
    require(read("lean-toolchain").strip() == "leanprover/lean4:v4.36.0", "Unexpected lean-toolchain")
    require(digest(Path("LICENSE").read_bytes()) == LICENSE_SHA, "LICENSE does not match verbatim Apache-2.0")
    pkg = next(p for p in load_json("lake-manifest.json")["packages"] if p["name"] == "mathlib")
    require(pkg["rev"] == MATHLIB_REV and pkg["inputRev"] == "v4.36.0", "Unexpected mathlib pin")
    require("nice " not in read("scripts/verify.sh"), "nice is prohibited in scripts/verify.sh")

    release = set(release_files())
    total = sum(p.stat().st_size for p in release)
    lean = {p for p in release if p.suffix == ".lean"}
    require(total <= 500 * 2**20 and set(SUPPORT) <= release, "Missing support file or size cap exceeded")
    require(
        all(Path(n).stat().st_size <= 2**20 for n in ("lakefile.toml", "comparator.json", "LICENSE"))
        and Path("formalization.yaml").stat().st_size <= 256 * 1024,
        "Configuration or license file exceeds Palomar cap",
    )
    extra = release - lean - set(SUPPORT) - {Path("README.md"), Path(".gitignore")}
    require(all(p.parts[0] == "docs" for p in extra), f"Unexpected files outside docs/: {extra}")
    require(len(lean) == 2775, f"Expected 2775 Lean files, found {len(lean)}")

    src = {p.with_suffix("").as_posix().replace("/", "."): read(p) for p in lean}
    for m, b in src.items():
        lines = b.splitlines()
        require(lines and lines[0].strip() == "module" and len(lines) <= 10000, f"Header or line cap: {m}")
        require(not BAN.search(b), f"Prohibited token in {m}")
        require(not DECL_BAN.search(b), f"Prohibited declaration in {m}")
        if m != "Challenge":
            require(not re.search(r"\bsorry\b|^\s*(?:public +)?import +Challenge\b", b, re.M),
                    f"Prohibited sorry or Challenge import in {m}")

    ch = src["Challenge"]
    require(len(ch.splitlines()) <= 1000 and len(ch.encode("utf-8")) <= 100 * 1024, "Challenge.lean exceeds cap")
    imp = {m: re.findall(r"^(?:public )?import ([\w.]+)$", b, re.M) for m, b in src.items()}
    require(imp["Challenge"] == ["Mathlib"], f"Unexpected Challenge imports: {imp['Challenge']}")
    require(len(re.findall(r"\bsorry\b", ch)) == len(TARGETS), "Challenge sorry count mismatch")
    for fname in ("Challenge", "Solution"):
        names = ["Sweep." + s for s in re.findall(r"^theorem +(\S+)", src[fname], re.M)]
        require(names == TARGETS, f"Theorem list mismatch in {fname}.lean")

    seen, todo = set(), ["Solution"]
    while todo:
        name = todo.pop()
        if name in seen or name == "Mathlib" or name.startswith("Mathlib."):
            continue
        require(name in src and name != "Challenge", f"Unexpected import: {name}")
        seen.add(name)
        todo.extend(imp[name])
    require(seen == set(src) - {"Challenge"},
            f"Unreachable Lean modules: {sorted(set(src) - seen - {'Challenge'})[:10]}")

    rows = manifest(lean | set(SUPPORT))
    lean_sha = digest(manifest(lean).encode("utf-8"))
    nc_sha = digest(noncomment_manifest(lean).encode("utf-8"))
    require(nc_sha == INVARIANT_NONCOMMENT_SHA, f"Non-comment Lean SHA256 changed! Got {nc_sha}")
    inputs_sha = digest(rows.encode("utf-8"))
    print(f"Package: {len(release)} files, {total} bytes ({total / 1024 / 1024:.2f} MiB).")
    print(f"Lean: {len(lean)} files, max {max(len(b.splitlines()) for b in src.values())} lines.")
    print(f"Challenge: {len(ch.splitlines())} lines, {len(ch.encode('utf-8'))} bytes, {len(TARGETS)} slots.")
    print(f"Solution: {len(seen)} reachable modules, 0 unreachable, independent of Challenge.")
    print(f"Non-comment Lean SHA256 {nc_sha}")
    print(f"Lean SHA256             {lean_sha}")
    print(f"Inputs SHA256           {inputs_sha}")
    return rows, lean_sha, nc_sha, inputs_sha, len(release), total


if __name__ == "__main__":
    rows, _, _, _, _, _ = audit()
    if sys.argv[1:] == ["--write-manifest"]:
        Path("docs/verification/sources.sha256").write_text(rows, encoding="utf-8")
        print("Wrote docs/verification/sources.sha256.")
    elif sys.argv[1:] == ["--manifest"]:
        require(
            rows.encode("utf-8") == Path("docs/verification/sources.sha256").read_bytes(),
            "Verification inputs differ from docs/verification/sources.sha256",
        )
        print("Manifest matches docs/verification/sources.sha256.")
    else:
        require(len(sys.argv) == 1, "usage: scripts/check.py [--manifest | --write-manifest]")
