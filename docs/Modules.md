# Module Architecture and Inventory

[Overview](../README.md) · [Independent specification](../Challenge.lean) ·
[Proofs](../Solution.lean) · [Proof guide](Proof.md) ·
[Upstream reuse](Reuse.md) · [Verification](Verification.md)

The repository contains **2,775** Lean `module` files totaling **274,148**
physical lines. [`Challenge.lean`](../Challenge.lean) (640 lines, 34,345 bytes)
imports only `Mathlib`. All remaining **2,774** `.lean` files form an acyclic
dependency DAG rooted at [`Solution.lean`](../Solution.lean) with **zero
unreachable or unused modules** and zero imports of `Challenge`. Every file
begins with `module` and stays well below Palomar's 10,000-line per-file limit
(longest file: [`BH/PairedPaths.lean`](../BH/PairedPaths.lean) at 4,143 lines).

## Directory-level summary

| Directory / file | Files | Physical lines | Role in the formalization |
| --- | ---: | ---: | --- |
| [`Challenge.lean`](../Challenge.lean) | 1 | 640 | Self-contained independent specification importing only `Mathlib`, defining all public observables and 39 theorem slots (`:= by sorry`). |
| [`Solution.lean`](../Solution.lean) | 1 | 499 | Public entry point proving all 39 comparison targets from `Sweep.*` without importing `Challenge`. |
| [`BaseSolution.lean`](../BaseSolution.lean) | 1 | 200 | Adapted canonical occupation, path-integral, and Mott coexistence entry point from `mott-winding-lean`. |
| [`Specification.lean`](../Specification.lean) | 1 | 165 | Adapted winding and physical-unit specification predicates from `mott-winding-lean`. |
| [`BH/`](../BH/) | 20 | 49,749 | Adapted canonical weak-coupling Bose–Einstein condensation and superfluid stiffness library from `cubic-bose-hubbard-bec-lean` (through `BH/Winding.lean`). |
| [`Mott/`](../Mott/) | 374 | 36,589 | Canonical labeled path-integral, activity, projection, and charge-decay library (368 identical to `mott-winding-lean`, 5 generalized charge-decay modules, and 1 new module `Mott/Capped.lean`). |
| [`Winding/`](../Winding/) | 612 | 48,280 | Adapted continuous-time and Duhamel cycle-winding, switch-circuit, and counterflow-cancellation library (all 612 identical to `mott-winding-lean`). |
| [`Sweep/`](../Sweep/) | 1,765 | 138,026 | New fixed-temperature separation, sharp high-repulsion cutoff, ideal endpoint, ordinary limits, $\theta\,\mathrm{PD}(1)$ convergence, current estimates, exact winding exponents, linear upper bound, Cauchy convergence to $\kappa$, and winding-length profile modules (including 13 stick/rank modules `Sweep/PD*.lean` adapted from `interchange-pd3-lean`). |
| **Total** | **2,775** | **274,148** | **0 unreachable modules; 0 `sorry` placeholders outside `Challenge.lean`.** |

## Top-level `Sweep/` subsystems imported by `Solution.lean`

[`Solution.lean`](../Solution.lean) imports 34 top-level `Sweep/` endpoint
modules, which partition the `Sweep/` layer into eight functional subsystems:

| Subsystem | Top-level endpoints in `Solution.lean` | Key internal entry points | Public theorems proved |
| --- | --- | --- | --- |
| 1. Model, canonical measure, and Peierls twist | `Sweep.Curvature` | `Sweep/Model.lean`, `Sweep/Bridge.lean`, `Sweep/Fock.lean`, `Sweep/Twist.lean`, `Sweep/Identities.lean` | `canonical`, `response`, `exchange_mass` |
| 2. Weak-coupling, ideal endpoint, and strong-coupling cutoffs | `Sweep.Separation`, `Sweep.SharpFreeze`, `Sweep.IdealEndpoint`, `Sweep.Singular` | `Sweep/Weak.lean`, `Sweep/Explicit.lean`, `Sweep/Ceilings.lean`, `Sweep/GeoCost.lean`, `Sweep/GeoData.lean`, `Sweep/SharpRight.lean`, `Sweep/MarkedMode.lean`, `Sweep/HeatCube.lean`, `Sweep/ExcitedLimit.lean`, `Sweep/IdealCross.lean` | `weak_phase`, `strong_phase`, `logarithmic`, `fixed_temperature`, `normal_intervals`, `ideal_endpoint`, `nonanalytic_edges` |
| 3. Multi-strip normal exchange phase and uniform mass | `Sweep.CommonMass`, `Sweep.LogWindow`, `Sweep.OpenArcPanel`, `Sweep.Simultaneous` | `Sweep/UniformTail.lean`, `Sweep/StripArea.lean`, `Sweep/LogBrackets.lean`, `Sweep/Stack.lean`, `Sweep/FullPair.lean`, `Sweep/Wedge.lean`, `Sweep/Density.lean` | `common_mass`, `logarithmic_mass`, `three_phases`, `cooling` (via `PhaseEdges`/`Isothermal`) |
| 4. Winding lower bounds, balance, and macroscopic events | `Sweep.CommonWinding`, `Sweep.LongBalance`, `Sweep.LargeBalanced`, `Sweep.WideBalance` | `Sweep/FullSignal.lean`, `Sweep/StripLimit.lean`, `Sweep/Penalty.lean`, `Sweep/HopMoment.lean`, `Sweep/BalanceModel.lean`, `Sweep/BalanceDecay.lean`, `Sweep/DeckGain.lean`, `Sweep/WideCompact.lean` | `individual_winding`, `finite_cycles`, `short_winding`, `opposite_winding`, `macroscopic_winding`, `winding_probability` |
| 5. Ordinary limits, concentration, and $P_{2, L} \to \theta^2 / 2$ | `Sweep.OrdinaryMass`, `Sweep.SquareMass`, `Sweep.StrongMass`, `Sweep.TicketResult`, `Sweep.ParcelResult` | `Sweep/CycleDisintegration.lean`, `Sweep/TagLimit.lean`, `Sweep/Outing.lean`, `Sweep/NoMiddle.lean`, `Sweep/PairCount.lean`, `Sweep/Frequency.lean`, `Sweep/TicketDrift.lean`, `Sweep/ParcelHalf.lean` | `ordinary_mass`, `moving_cutoff`, `strong_concentration`, `moving_concentration`, `pair_half_bound`, `pair_limit` |
| 6. Successor readings, $\theta\,\mathrm{PD}(1)$, cycle-length law, and unified separation | `Sweep.SampleResult`, `Sweep.PDResult`, `Sweep.LengthResult`, `Sweep.ExactEdges` | `Sweep/SegmentWorld.lean`, `Sweep/Visit.lean`, `Sweep/SampleReader.lean`, `Sweep/PDSticks.lean`–`Sweep/PDPass.lean`, `Sweep/LengthWindow.lean`, `Sweep/OrdinaryEdge.lean`, `Sweep/OneWing.lean` | `successor_limit`, `ranked_limit`, `cycle_length_law`, `ordinary_separation` |
| 7. Hop moments, current bounds, and exact winding exponents | `Sweep.LegResult`, `Sweep.CurrentEstimate`, `Sweep.CurrentBall`, `Sweep.FlowReal`, `Sweep.PinMesh`, `Sweep.SoftMesh`, `Sweep.SoftCross`, `Sweep.ScaleResult`, `Sweep.FourthResult`, `Sweep.SlotResult` | `Sweep/LegActivity.lean`, `Sweep/CurrentSign.lean`, `Sweep/TraceTest.lean`, `Sweep/GreenEnergy.lean`, `Sweep/GreenWaves.lean`, `Sweep/MarkCash.lean`, `Sweep/CrossTotal.lean`, `Sweep/MissedPlan.lean` | `leg_moment`, `subballistic_winding`, `current_bound`, `current_laplace`, `winding_exponent`, `winding_square`, `winding_localization` |
| 8. Linear upper bound, Cauchy limit $\kappa$, profile, and cooling synthesis | `Sweep.PoleLinear`, `Sweep.GrainResponse` | `Sweep/BlurResult.lean`, `Sweep/WaveResult.lean`, `Sweep/PoleCoercive.lean`, `Sweep/DuoLimit.lean`, `Sweep/DuoWinding.lean`, `Sweep/AxisHistory.lean`, `Sweep/MintLimit.lean`, `Sweep/GrainWedge.lean`, `Sweep/PhaseSet.lean`, `Sweep/Isothermal.lean`, `Sweep/PhaseFull.lean`, `Sweep/PhaseCooling.lean`, `Sweep/PhaseEdges.lean` | `winding_linear`, `winding_limit` (plus auxiliary verified synthesis theorems `single_sweep`, `full_result`, `full_cooling`, `winding_profile`) |

## Support scripts and metadata

| File | Purpose |
| --- | --- |
| [`scripts/check.py`](../scripts/check.py) | Offline audit of metadata, Apache-2.0 license, Palomar contracts, import-graph reachability, prohibited tokens, non-comment Lean SHA-256 invariance, and input manifest (`docs/verification/sources.sha256`). |
| [`scripts/verify.sh`](../scripts/verify.sh) | Single-pass Linux `x86_64` verification wrapper (`VERIFY_JOBS` bounded parallelism, single-threaded Lean workers). |
| [`scripts/verify.py`](../scripts/verify.py) | Drives the clean Lake build, static source/metadata audit, axiom report across all 39 targets + 4 auxiliary synthesis theorems, and dual-kernel Lake Comparator replay (`con-ron --jobs=2 --verified` + Lean default kernel). |
| [`scripts/geodesic.py`](../scripts/geodesic.py) | Standalone Python 3 generator reproducing the 2,358-row integer transfer witness in `Sweep/GeoData.lean` (outside the proof; all inequalities are checked by Lean's kernel). |
| [`.github/workflows/palomar-preflight.yml`](../.github/workflows/palomar-preflight.yml) | Manual GitHub Actions workflow invoking `PalomarRegistry/PalomarSubmission` on `palomar-standard-v1`. |
