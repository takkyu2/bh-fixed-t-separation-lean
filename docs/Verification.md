# Verification and Reproduction

[Overview](../README.md) · [Independent specification](../Challenge.lean) ·
[Proofs](../Solution.lean) · [Module guide](Modules.md) ·
[Proof guide](Proof.md) · [Upstream reuse](Reuse.md) ·
[Axioms log](verification/axioms.log) · [Kernel log](verification/kernel.log) ·
[Source log](verification/source.log) · [Verdict log](verification/verdict.log) ·
[Input manifest](verification/sources.sha256)

This document records the `x86_64` Linux verification executed on the complete
2,775-file Lean 4.36.0 formalization together with the post-packaging offline
integrity and non-comment invariance checks on this standalone repository.

## Recorded `x86_64` Linux dual-kernel verification

The complete single-pass verification on `x86_64` Linux (Lean 4.36.0, Mathlib
v4.36.0, `lake build +Solution +Challenge`, axiom audit across all 39 registered
comparison targets plus the four auxiliary synthesis theorems in `Solution`'s
dependency closure, and dual-kernel Lake Comparator replay with
`con-ron --jobs=2 --verified` and Lean's default kernel) passed with exit
status `0`, zero build warnings outside the 39 intentional `:= by sorry` slots
in `Challenge.lean`, and zero `sorry` placeholders in `Solution` and all 2,773
imported project modules.

The six verbatim baseline logs from that verified Linux run are preserved under
[`docs/verification/`](verification/):

| Recorded log | Contents verified |
| --- | --- |
| [`docs/verification/toolchain.log`](verification/toolchain.log) | `Lean (version 4.36.0, x86_64-unknown-linux-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)` |
| [`docs/verification/source.log`](verification/source.log) | `2,775` Lean `module` files, max `4,143` lines, `Challenge.lean` `640` lines (`34,339` bytes pre-packaging), `0` solution holes, `LICENSE` SHA-256 `cfc7749b...`, Mathlib `fc4f59e5...`, pre-packaging `lean_sha256` `03cd4f38...` |
| [`docs/verification/targets.log`](verification/targets.log) | All 39 target names in `comparator.json` (`Sweep.canonical` through `Sweep.winding_limit`) |
| [`docs/verification/axioms.log`](verification/axioms.log) | Exact `#print axioms` output confirming `[propext, Classical.choice, Quot.sound]` only for all 39 registered targets plus the four auxiliary synthesis theorems (`Sweep.single_sweep`, `Sweep.full_result`, `Sweep.full_cooling`, `Sweep.winding_profile`) |
| [`docs/verification/kernel.log`](verification/kernel.log) | `con-ron: accepted 95073 declarations (--verified)`, `con-ron kernel accepts the solution`, `Lean default kernel accepts the solution`, `Your solution is okay!` |
| [`docs/verification/verdict.log`](verification/verdict.log) | `Lean 4.36.0 kernel + con-ron --jobs=2 --verified`, `lake comparator exit 0`, `accepted` for all 39 registered targets |

## Standalone packaging updates after the Linux verification run

Packaging this standalone repository for public release and Palomar Registry
submission left **100% of executable Lean code, definitions, theorem statements,
and proof terms across all 2,775 `.lean` files byte-for-byte identical** to the
verified Linux snapshot. Specifically:

1. **Comment-only Lean cleanups (0 non-comment code changes).**
   * Synchronized one single-line docstring in `BH/KineticControl.lean` with
     published `cubic-bose-hubbard-bec-lean` (removing an internal milestone
     tag), bringing all 20 `BH/` modules into byte-for-byte agreement with
     `cubic-bose-hubbard-bec-lean`.
   * Synchronized 22 comment-only files (`Specification.lean`, five `Mott/`
     headers, and sixteen `Winding/` docstrings) with published
     `mott-winding-lean`, bringing `BaseSolution.lean`, `Specification.lean`,
     all 612 `Winding/` modules, and 368 `Mott/` modules into byte-for-byte
     agreement with `mott-winding-lean`.
   * Updated provenance and notation comments in `Challenge.lean` (fixing
     `L/λ` to `L/d` in the docstring of `balanced` and citing published
     `interchange-pd3-lean`), `Sweep/BalanceModel.lean` (same `L/d` docstring
     fix), `Sweep/Density.lean`, `Sweep/SquareMass.lean`, the 13
     `Sweep/PD*.lean` provenance headers (pointing to `interchange-pd3-lean`
     and `docs/Reuse.md`), and 20 British-spelling comments in `Sweep/`.
   * Verified programmatically via [`scripts/check.py`](../scripts/check.py)
     that the comment-stripped SHA-256 across all 2,775 `.lean` files is
     **identically**
     `6929ca5ce788415d6dace7831eb36140998ace5e99cbebd6d7a0c87446b5adbc` before
     and after packaging.
2. **Release documentation, metadata, and scripts.**
   * Replaced the Japanese research README and source note with the English
     release suite (`README.md`, `docs/Proof.md`, `docs/Modules.md`,
     `docs/Reuse.md`, `docs/Verification.md`), updated
     [`formalization.yaml`](../formalization.yaml) to v0.4 person-object
     provenance, added [`CITATION.cff`](../CITATION.cff) and
     [`.github/workflows/palomar-preflight.yml`](../.github/workflows/palomar-preflight.yml),
     moved the Linux verification runner to
     [`scripts/verify.sh`](../scripts/verify.sh) (removing `nice`), and added
     the offline integrity and manifest checker
     [`scripts/check.py`](../scripts/check.py).
   * Generated [`docs/verification/sources.sha256`](verification/sources.sha256)
     covering all 2,787 verification inputs (all 2,775 `.lean` files plus 12
     configuration, license, workflow, and script files).

## Pinned environment and input fingerprints

| Item | Checked value |
| --- | --- |
| Lean toolchain | `leanprover/lean4:v4.36.0` (commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`) |
| Mathlib | `v4.36.0` (commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, 9 pinned packages) |
| `LICENSE` SHA-256 | `cfc7749b96f63bd31c3c42b5c471bf756814053e847c10f3eb003417bc523d30` (verbatim Apache-2.0) |
| `con-ron` accepted declarations | `95,073` (`--jobs=2 --verified`, plus Lean default kernel acceptance) |
| Non-comment Lean SHA-256 (invariant across all 2,775 `.lean` files) | `6929ca5ce788415d6dace7831eb36140998ace5e99cbebd6d7a0c87446b5adbc` |
| Pre-packaging Linux VM `lean_sha256` (`docs/verification/source.log`) | `03cd4f3875e21e45d2268f968b995fe4b00b41986e7cf7dccfee939a427c7308` |
| Final standalone `Lean SHA256` (manifest format, 2,775 `.lean` files) | `22d59659be7fd65bc6c6cf03f6ab0bb32ee3846bc81d6793f5e8906cd3e9c2e4` |
| Final standalone `Inputs SHA256` (2,787 verification inputs) | `c8c6a2f7b679eea796ea38e6ed938be386b7a6ffffba19e94499b02bda7701f4` |
| Lean source inventory | `2,775` `module` files (`274,148` lines); longest `BH/PairedPaths.lean` (`4,143` lines); `Challenge.lean` (`640` lines, `34,345` bytes) |
| `comparator.json` | 39 targets in `Sweep.*`; `permitted_axioms = [propext, Classical.choice, Quot.sound]`; no `external_kernels` key |

## Reproducing the checks

Offline integrity, metadata, reachability, non-comment invariance, and manifest
verification (no Lean installation required):

```sh
python3 -B scripts/check.py --manifest
```

Full single-pass verification and dual-kernel Lake Comparator replay on an
`x86_64` Linux host with Lean 4.36.0, `lake`, `bubblewrap`, and `con-ron`:

```sh
lake exe cache get
VERIFY_JOBS=4 ./scripts/verify.sh
```

In [`scripts/verify.sh`](../scripts/verify.sh), each Lean worker runs single-threaded
(`LEAN_NUM_THREADS=1`, `OMP_NUM_THREADS=1`, `PYTHONHASHSEED=0`), independent
verification steps run concurrently up to `VERIFY_JOBS`, and
[`scripts/verify.py`](../scripts/verify.py) writes a temporary comparator config
enabling `con-ron --jobs=2 --verified` without modifying the committed
[`comparator.json`](../comparator.json). Use `./scripts/verify.sh --record`
only when refreshing baseline logs after an intentional source change. Hosted
Palomar runner execution, online ORCID resolution, and registry acceptance
decisions lie outside this local self-assessment.
