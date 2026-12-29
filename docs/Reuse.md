# Upstream Provenance and Adapted Infrastructure

[Overview](../README.md) · [Proof guide](Proof.md) ·
[Module guide](Modules.md) · [Verification](Verification.md)

## Overview of adapted libraries and new contributions

This standalone Apache-2.0 repository contains **2,775** Lean `module` files
(`274,148` physical lines), with zero unused modules outside `Challenge.lean`.
It adapts three published companion Apache-2.0 Lean 4.36.0 repositories by the
same author and adds **1,765** new `Sweep/` proof modules, one new `Mott/`
module (`Mott/Capped.lean`), five generalized `Mott/` charge-decay modules,
`Challenge.lean`, `Solution.lean`, and the external geodesic witness generator
`scripts/geodesic.py`. No external theorem or numerical estimate from any paper
is assumed as a logical axiom.

| Directory / files | Total files | Identical to upstream | Adapted / generalized | New in this repo | Upstream source |
| --- | ---: | ---: | ---: | ---: | --- |
| [`BH/`](../BH/) | 20 | 20 | 0 | 0 | [`cubic-bose-hubbard-bec-lean`](https://github.com/takkyu2/cubic-bose-hubbard-bec-lean) (`7a1e0cb`, [Zenodo](https://doi.org/10.5281/zenodo.25576090)) |
| [`Winding/`](../Winding/) | 612 | 612 | 0 | 0 | [`mott-winding-lean`](https://github.com/takkyu2/mott-winding-lean) (`dd73f1d`, [Zenodo](https://doi.org/10.5281/zenodo.25613873)) |
| [`BaseSolution.lean`](../BaseSolution.lean), [`Specification.lean`](../Specification.lean) | 2 | 2 | 0 | 0 | [`mott-winding-lean`](https://github.com/takkyu2/mott-winding-lean) (`dd73f1d`, [Zenodo](https://doi.org/10.5281/zenodo.25613873)) |
| [`Mott/`](../Mott/) | 374 | 368 | 5 | 1 | [`mott-winding-lean`](https://github.com/takkyu2/mott-winding-lean) (`dd73f1d`, [Zenodo](https://doi.org/10.5281/zenodo.25613873)) |
| [`Sweep/PD*.lean`](../Sweep/) (13 adapted stick/rank modules) | 13 | 0 | 13 | 0 | [`interchange-pd3-lean`](https://github.com/takkyu2/interchange-pd3-lean) (`3f93fa0`, [Zenodo](https://doi.org/10.5281/zenodo.25667899)) |
| [`Sweep/`](../Sweep/) (all other modules) | 1,752 | 0 | 0 | 1,752 | New in this repository |
| [`Challenge.lean`](../Challenge.lean), [`Solution.lean`](../Solution.lean) | 2 | 0 | 0 | 2 | New in this repository |
| **Total** | **2,775** | **1,002** | **18** | **1,755** | |

## 1. Weak-coupling canonical stiffness (`BH/`)

All 20 modules under [`BH/`](../BH/) (ending at [`BH/Winding.lean`](../BH/Winding.lean))
are byte-for-byte identical to the published repository
[`cubic-bose-hubbard-bec-lean`](https://github.com/takkyu2/cubic-bose-hubbard-bec-lean)
at commit `7a1e0cbc6633c42036516b65c4211b0ca1f0aad2`
([Zenodo Concept DOI 10.5281/zenodo.25576090](https://doi.org/10.5281/zenodo.25576090)).
In [`Sweep/Weak.lean`](../Sweep/Weak.lean), `Sweep.Basis.free_eq` identifies
the Peierls-twisted canonical free energy in the labeled presentation with
`BH.freePhysical`, allowing `Sweep/Weak.lean` and `Sweep/OrdinaryEdge.lean` to
consume:

* `BH.quantitative_bounds` for the finite-volume lower bound $Y_L \ge 161/100$
  on $L \ge 3$ across $2^{18} / v \le g \le 2^{-26}$;
* `BH.optical_chain` for the all-coupling diamagnetic upper bound $Y_L \le 2$
  for all $v > 0, g > 0, L \ge 3$.

## 2. Strong-coupling path-integral and winding infrastructure (`Mott/`, `Winding/`, `BaseSolution.lean`, `Specification.lean`)

From the published companion repository
[`mott-winding-lean`](https://github.com/takkyu2/mott-winding-lean) at commit
`dd73f1d12dbf092341e874f9b71236dbe1f1932c`
([Zenodo Concept DOI 10.5281/zenodo.25613873](https://doi.org/10.5281/zenodo.25613873)),
which itself adapts [`mott-cycles-3d-lean`](https://github.com/takkyu2/mott-cycles-3d-lean)
([Zenodo Concept DOI 10.5281/zenodo.25577104](https://doi.org/10.5281/zenodo.25577104)):

* [`BaseSolution.lean`](../BaseSolution.lean),
  [`Specification.lean`](../Specification.lean), all **612** modules under
  [`Winding/`](../Winding/), and **368** modules under [`Mott/`](../Mott/) are
  byte-for-byte identical to `mott-winding-lean`.
* To obtain the explicit temperature-independent strong-coupling threshold
  $g \ge 10^{19}$ across all $v \ge 1$, this repository adds one new module
  [`Mott/Capped.lean`](../Mott/Capped.lean) and generalizes five existing
  `Mott/` modules:
  * [`Mott/Light.lean`](../Mott/Light.lean)
  * [`Mott/Charge.lean`](../Mott/Charge.lean)
  * [`Mott/OpenDecay.lean`](../Mott/OpenDecay.lean)
  * [`Mott/StiffDecay.lean`](../Mott/StiffDecay.lean)
  * [`Mott/ChargeDecay.lean`](../Mott/ChargeDecay.lean)

  Specifically, on time-strip widths $512 \le w \le 576$, `Mott/Capped.lean`
  assigns a capped per-hop logarithmic cost of $33$: each active cell receives
  $33/2$, spends at most $1 + w/128$, and retains at least $11$ to re-derive
  the spacetime activity sums and canonical projection estimates needed in
  [`Sweep/Explicit.lean`](../Sweep/Explicit.lean).

## 3. Stick-breaking and Poisson–Dirichlet combinatorics (`Sweep/PD*.lean`)

From the published companion repository
[`interchange-pd3-lean`](https://github.com/takkyu2/interchange-pd3-lean) at
commit `3f93fa01783f0bfb98e3999b8981066699f4f8f1`
([Hexagon 2612.08653](https://hexagonmath.org/2612.08653),
[Zenodo Concept DOI 10.5281/zenodo.25667899](https://doi.org/10.5281/zenodo.25667899)),
13 modules of pure stick-breaking, ranking, finite-permutation moment, and
continuous-function approximation infrastructure are adapted under `Sweep/`:

* [`Sweep/PDSticks.lean`](../Sweep/PDSticks.lean) (from `PD3/Sticks.lean`,
  decoupled from the random-interchange model)
* [`Sweep/PDDescending.lean`](../Sweep/PDDescending.lean) (from `PD3/Descending.lean`)
* [`Sweep/PDShift.lean`](../Sweep/PDShift.lean) (from `PD3/Shift.lean`)
* [`Sweep/PDStickMoment.lean`](../Sweep/PDStickMoment.lean) (from `PD3/StickMoment.lean`)
* [`Sweep/PDExpansion.lean`](../Sweep/PDExpansion.lean) (from `PD3/Expansion.lean`)
* [`Sweep/PDPermPieces.lean`](../Sweep/PDPermPieces.lean) (from `PD3/PermPieces.lean`,
  decoupled from the random-interchange model)
* [`Sweep/PDDisjointMerge.lean`](../Sweep/PDDisjointMerge.lean) (from `PD3/DisjointMerge.lean`)
* [`Sweep/PDRootCount.lean`](../Sweep/PDRootCount.lean) (from `PD3/RootCount.lean`)
* [`Sweep/PDCycleCount.lean`](../Sweep/PDCycleCount.lean) (from `PD3/CycleCount.lean`)
* [`Sweep/PDMomentCount.lean`](../Sweep/PDMomentCount.lean) (from `PD3/MomentCount.lean`)
* [`Sweep/PDSimplex.lean`](../Sweep/PDSimplex.lean) (from `PD3/Simplex.lean`)
* [`Sweep/PDApproximate.lean`](../Sweep/PDApproximate.lean) (from `PD3/Approximate.lean`)
* [`Sweep/PDEwens.lean`](../Sweep/PDEwens.lean) (extracting the random-stick
  moment calculation from `PD3/MatchedMoments.lean` and supplying the block
  conditions)

The definitions of `PD3.Sticks`, `PD3.sticks`, `PD3.remainder`, `PD3.piece`,
`PD3.stickKey`, `PD3.atRank`, `PD3.descending`, `PD3.pd`, and `PD3.pack` in
[`Challenge.lean`](../Challenge.lean#L428) follow the same conventions. No
result about the random-interchange model is imported or assumed; all
canonical Bose–Hubbard successor-law, moment-matching, and $\ell^p$ convergence
proofs in `Sweep/PDLink.lean` through `Sweep/PDResult.lean` are proved anew.

## 4. New contributions (`Sweep/` and `scripts/geodesic.py`)

All remaining 1,752 modules under [`Sweep/`](../Sweep/), together with
[`Challenge.lean`](../Challenge.lean), [`Solution.lean`](../Solution.lean), and
[`scripts/geodesic.py`](../scripts/geodesic.py), are new to this repository.
They establish fixed-temperature endpoint separation, nonanalyticity of upper
edges, exact evaluation of the $g = 0$ free endpoint, the sharp
$2 v / \log(9/7)$ high-repulsion cutoff, uniform logarithmic-cutoff mass bounds,
ordinary thermodynamic limits and $L^p$ concentration of cycle-length tails,
exact convergence $P_{2, L} \to \theta^2 / 2$, successor permutation limits,
weak convergence in $\ell^p$ ($p > 1$) to $\theta\,\mathrm{PD}(1)$, the uniform
cycle-length law, exact current quadratic and Laplace bounds, winding growth
exponents $1$ and $2$, macroscopic winding localization, removal of logarithmic
factors, direct finite-box Cauchy convergence of $I_L / L \to \kappa > 0$ and
$J_L / L \to -\kappa$, the uniform winding-length profile
$\kappa \max(1 - \rho / \theta, 0)^2$, and full-measure cooling asymptotics.
