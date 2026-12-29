# Mathematical Proof Guide

[Overview](../README.md) · [Independent specification](../Challenge.lean) ·
[Proofs](../Solution.lean) · [Module guide](Modules.md) ·
[Upstream reuse](Reuse.md) · [Verification](Verification.md)

This guide explains the mathematical architecture of the formalization in
[`Sweep/`](../Sweep/) and [`Solution.lean`](../Solution.lean), mapping each
stage of the proof to the corresponding Lean modules. All 39 registered
comparison theorems in [`Challenge.lean`](../Challenge.lean) and the four
synthesis theorems in `Solution`'s dependency closure (`Sweep.single_sweep`,
`Sweep.full_result`, `Sweep.full_cooling`, and `Sweep.winding_profile`) are
proved unconditionally from Lean's three standard axioms.

## 1. Canonical path-integral representation and Peierls response

In [`Sweep/Model.lean`](../Sweep/Model.lean), [`Sweep/Bridge.lean`](../Sweep/Bridge.lean),
[`Sweep/Fock.lean`](../Sweep/Fock.lean), [`Sweep/Identities.lean`](../Sweep/Identities.lean),
and [`Sweep/Curvature.lean`](../Sweep/Curvature.lean):

* **Labeled canonical symmetrization.** With $N = V = L^3$ labeled particles
  on $\Lambda_L = (\mathbb{Z}/L\mathbb{Z})^3$ and hopping unit $t > 0$,
  summing $\mathrm{e}^{-v H_L(g)}(x, x \circ \sigma)$ over all $\sigma \in S_N$
  and dividing by $N!$ projects onto the full symmetric Fock sector with no
  occupation cutoff (`Sweep.canonical`).
* **Uniformized path measure.** Shifting the diagonal interaction by
  $s_0 = v g N^2$ makes every event weight nonnegative, yielding an absolutely
  summable series over words $w$ of arbitrary finite length $n \ge 0$
  (dominated by $\sum_n 4^n \mathbb{P}(\text{len} = n) < \infty$) whose
  marginal on closing permutations equals the Gibbs permutation law `law`.
* **Exact Peierls twist curvature.** Assigning phase $\exp(\pm \mathrm{i} \varphi / L)$
  to hops along axis $i$ yields a cosine characteristic series
  $\mathrm{Re}\, Z_{i, L}(\varphi) / Z_L = \mathbb{E}[\cos(\varphi W_i)]$
  (`Sweep/Twist.lean`). Termwise differentiation dominated by the $4^n$
  majorant yields exact two-sided derivatives $`F'_{i, L}(0) = 0`$ and
  $`F''_{i, L}(0) = \mathbb{E}[W_i^2] / v`$, establishing
  $Y_L = L^2 F''_{i, L}(0) / L^3 = \mathbb{E}[W_i^2] / (v L)$ and the
  cycle decomposition $\mathbb{E}[W_i^2] = I_L + J_L$ (`Sweep.response`).
* **Finite-volume exchange identities.** Counting labels on cycles of length
  $> k$ yields $\sum_{k = 0}^{V - 1} T_{k, L} = 1 + (V - 1) P_{2, L}$,
  $P_{2, L} \le T_{k, L} + k / V$, and $P_- \le \theta_- \le \theta_+$
  (`Sweep.exchange_mass`).

## 2. Weak-coupling superfluid stiffness and the free endpoint $g = 0$

* **Weak-coupling superfluid window (`Sweep/Weak.lean`, `Sweep/OrdinaryEdge.lean`).**
  Identifying the Peierls-twisted labeled trace with the occupation-number free
  energy `BH.freePhysical` of [`BH/Winding.lean`](../BH/Winding.lean) gives
  $Y_L \le 2$ for all $v > 0, g > 0, L \ge 3$ and $Y_L \ge 161/100$ whenever
  $2^{18} / v \le g \le 2^{-26}$ (in particular uniformly for all $L \ge 3$ on
  $[2^{-27}, 2^{-26}]$ when $v \ge 2^{45}$), proving `Sweep.weak_phase` and the
  sliding weak-coupling clause of `Sweep.ordinary_separation`.
* **Ideal Bose gas endpoint $g = 0$ (`Sweep/MarkedMode.lean` through `Sweep/IdealEndpoint.lean`).**
  Fixing $N = V = L^3$ at $g = 0$, marking one cycle and summing the remaining
  particles over all permutations diagonalizes the twisted heat kernel in the
  periodic plane-wave basis (`Sweep/ModeClosure.lean`). The excited-mode
  contribution per site for cycle length $j + 1$ is bounded by
  $1000 / (v (j + 1)^{3/2})$ (`Sweep/HeatCube.lean`) and converges to the
  exact 3D heat integral `idealTerm v j` (`Sweep/ExcitedLimit.lean`).
  Zero-momentum occupancy concentrates in $L^2$ at
  $\theta = 1 - \sum_{j = 0}^\infty Q_v(j) \in [31/32, 1)$ for $v \ge 2^{45}$
  (`Sweep/GroundLimit.lean`), giving fixed- and moving-cutoff limits
  (`Sweep/FixedLength.lean`), $P_{2, L} \to \theta^2 / 2$, $Y_L \to 2 \theta$
  (`Sweep/GridResponse.lean`), and exact vanishing $J_L = 0$ for every $L$ by
  single-cycle spatial reflection symmetry (`Sweep/IdealCross.lean`), proving
  `Sweep.ideal_endpoint`.

## 3. Temperature-independent strong-coupling decay and the sharp $2 v / \log(9/7)$ cutoff

* **Capped logarithmic cost and $g \ge 10^{19}$ (`Mott/Capped.lean`, `Sweep/Explicit.lean`, `Sweep/Ceilings.lean`).**
  On time-strip widths $512 \le w \le 576$, `Mott/Capped.lean` fixes the
  per-hop logarithmic cost at $33$, leaving an unused margin of at least $11$
  per active spacetime cell. Re-proving the spacetime activity sums and
  canonical projection estimates yields exponential decay of both one-body
  correlations and $Y_L$ for every $v \ge 1$ and $g \ge 10^{19}$, plus the
  coarse high-repulsion bounds at $g \ge 384 v$ and $g \ge 480 v$
  (`Sweep.strong_phase`).
* **Sharp $2 v / \log(9/7)$ cutoff (`Sweep/ActiveBonds.lean` through `Sweep/SharpFreeze.lean`).**
  Opening a spatial bond only when a two-hop process genuinely swaps two
  particles (`Sweep/ActiveBonds.lean`, `Sweep/Held.lean`) and conditioning on
  charge-neutral versus charged processes (`Sweep/CanonicalBonds.lean`,
  `Sweep/BondHistory.lean`) reduces the bound for $2 v / g \le \log(9/7)$ to
  independent bond activation probability $2/9$ plus a small defect weight.
  A 2,358-row integer transfer witness in [`Sweep/GeoData.lean`](../Sweep/GeoData.lean)
  (regenerable via [`scripts/geodesic.py`](../scripts/geodesic.py) and verified
  directly by Lean's kernel reduction via `Sweep/GeoCost.lean`) bounds the
  cubic geodesic exploration (`Sweep/GeoDecay.lean`, `Sweep/GeoExplore.lean`),
  yielding uniform exponential cycle-length tails $T_{k, L} \le A \mathrm{e}^{-c k}$
  and $P_{2, L} = O(1/V)$ for all $L \ge 3$ (`Sweep/SharpRight.lean`), and
  exponential decay of $I_L + \mathbb{E}[W_i^2]$ for all $L \ge 19$ via missing
  coordinate slices and fourth hop-moment bounds (`Sweep/Missed.lean`,
  `Sweep/PowerCost.lean`, `Sweep/SharpFreeze.lean`), proving `Sweep.logarithmic`.

## 4. Multi-strip normal exchange phase, endpoint separation, and nonanalyticity

* **Single-strip mass and logarithmic-cutoff bounds (`Sweep/UniformTail.lean` through `Sweep/LogWindow.lean`).**
  Subdividing the exchange period $s = 2 v / g$ into $k$ strips of width in
  $[\sigma, 2 \sigma]$ and coupling forward and reverse circuits across an
  arbitrary exterior permutation (`Sweep/Mirror.lean`, `Sweep/DoubleAvoid.lean`,
  `Sweep/Debris.lean`, `Sweep/PrefixTests.lean`) gives an injective map from
  the core of the auxiliary box to the physical time slice
  (`Sweep/Enrollment.lean`, `Sweep/CoreMean.lean`, `Sweep/StripArea.lean`),
  proving uniform mass $T_{L^2, L} \ge 31/32$ (`Sweep.common_mass`) and
  logarithmic-cutoff bounds $T_{\lfloor V / d \rfloor, L} \ge 31/32$ and
  $P_{2, L} \ge 31/(64 d)$ with $d = A(1 + \lfloor \log_2 L \rfloor)$
  (`Sweep/LogBrackets.lean`, `Sweep/LogShadow.lean`, `Sweep.logarithmic_mass`).
* **Temperature-independent pair lower bound (`Sweep/Stack.lean` through `Sweep/FullPair.lean`).**
  Encoding the strip index into a stacked canonical labeling
  (`Sweep/Stack.lean`, `Sweep/PlantRealized.lean`, `Sweep/StackLaw.lean`) and
  controlling multi-strip rare events and long shells (`Sweep/TimeBudget.lean`,
  `Sweep/StackRare.lean`, `Sweep/FarFlow.lean`, `Sweep/StackEarly.lean`,
  `Sweep/DenseCuts.lean`, `Sweep/StackGain.lean`) yields a $k$-independent
  lower bound $P_- \ge p > 0$ throughout $G \le g \le 2 v / \sigma$
  (`Sweep/Wedge.lean`, `Sweep/Simultaneous.lean`, `Sweep.three_phases`).
* **Endpoint separation, relative Lebesgue measure, and nonanalyticity.**
  Combining the three regimes establishes strict separation of positive-set
  suprema (`Sweep/Separation.lean`, `Sweep.fixed_temperature`), Borel
  measurability and relative measure $\to 1$ on $[0, 2 v / S]$
  (`Sweep/Density.lean`, `Sweep.normal_intervals`), diverging endpoint ratio on
  cooling (`Sweep/PhaseEdges.lean`, `Sweep.cooling`), and failure of real
  analyticity of $Y_+$, $P_-$, and $\theta_+$ at their respective upper
  endpoints via Mathlib's isolated-zero rigidity (`Sweep/Singular.lean`,
  `Sweep.nonanalytic_edges`).

## 5. Ordinary thermodynamic limits, concentration, $P_{2, L} \to \theta^2 / 2$, and $\theta\,\mathrm{PD}(1)$

* **Fixed-cutoff ordinary limits (`Sweep/CycleDisintegration.lean` through `Sweep/OrdinaryMass.lean`).**
  For all $v \ge 1, g \ge 10^{19}$, disintegrating a fixed-length cycle of
  length $j$ leaves a canonical background of charge $-j$
  (`Sweep/TagCoordinates.lean`, `Sweep/TagSector.lean`). Exponential locality
  beyond distance $d$ (`Sweep/Transfer.lean`, `Sweep/TagDiagonal.lean`,
  `Sweep/TagTransport.lean`), fixed-charge removal (`Sweep/LocalEstimate.lean`),
  and centered chemical-potential comparison between two arbitrary boxes $L, P$
  (`Sweep/PatchCenter.lean`, `Sweep/TagContinuumTime.lean`,
  `Sweep/TagScales.lean`, `Sweep/TagLimit.lean`) yield Cauchy convergence of
  $T_{k, L}$ for every fixed $k$, hence $\theta = \theta_- = \theta_+$
  (`Sweep.ordinary_mass`).
* **Absence of intermediate cycle mass and $L^p$ concentration (`Sweep/Outing.lean` through `Sweep/StrongMass.lean`).**
  Stopping backward trajectories at their first exit from a fixed radius
  (`Sweep/Outing.lean`, `Sweep/ArcProbability.lean`) and using
  $\mathbb{E}[\sum_x n_x^2] \le 33 V$ (`Sweep/SquareLoad.lean`,
  `Sweep/Crowd.lean`) eliminates intermediate mass between large fixed cutoffs
  and $L^2$ (or $k_L$ with $k_L^p L \le V^p$), proving `Sweep.moving_cutoff`.
  Disintegrating pairs of fixed-length cycles into a background of charge $-2j$
  (`Sweep/PairCount.lean`, `Sweep/ProductTags.lean`, `Sweep/TwinApprox.lean`,
  `Sweep/Frequency.lean`) yields vanishing variance and
  $\limsup P_{2, L} \le \theta^2$ (`Sweep.strong_concentration`), upgrading via
  boundedness on $[0, 1]$ to $L^p$ concentration at moving cutoffs for all
  $p > 0$ (`Sweep/Concentration.lean`, `Sweep/MassMoments.lean`,
  `Sweep.moving_concentration`).
* **Exact pair limit $\theta^2 / 2$ (`Sweep/TicketPath.lean` through `Sweep/ParcelResult.lean`).**
  Upper bound: switching selected occupation ranks between two distinct sites
  (`Sweep/TicketPath.lean`, `Sweep/TicketDrift.lean`) produces the
  split–merge balance $2 \sum_D a_D^2 - (\sum_D a_D)^2$ (`Sweep/TicketLink.lean`)
  controlled by local occupancy bounds (`Sweep/TicketError.lean`,
  `Sweep/TicketPrior.lean`, `Sweep/TicketMean.lean`), proving
  $\limsup P_{2, L} \le \theta^2 / 2$ (`Sweep.pair_half_bound`).
  Lower bound: propagating independent cycle markers across overlapping boxes
  (`Sweep/Spray.lean`, `Sweep/OrbitBound.lean`, `Sweep/ParcelWorld.lean`,
  `Sweep/LoadSteady.lean`) together with pinned two-root bounds
  (`Sweep/PinRoots.lean` through `Sweep/PinRegular.lean`,
  `Sweep/ParcelPeriod.lean`, `Sweep/ParcelHalf.lean`) proves
  $\liminf P_{2, L} \ge \theta^2 / 2$, establishing $P_{2, L} \to \theta^2 / 2$
  (`Sweep.pair_limit`).
* **Successor permutations, $\theta\,\mathrm{PD}(1)$ weak limit, and cycle-length law (`Sweep/SegmentFlux.lean` through `Sweep/LengthResult.lean`).**
  Extending spatial comparison to arbitrary cycle segments
  (`Sweep/SegmentFlux.lean`, `Sweep/SegmentWorld.lean`), controlling
  first-visit orthogonality (`Sweep/Visit.lean`, `Sweep/ContactBudget.lean`),
  and calibrating against the exact pair limit (`Sweep/VisitCalibrate.lean`,
  `Sweep/SampleLimit.lean`, `Sweep/SampleReader.lean`) prove that every
  $r$-sample successor permutation occurs with limiting probability
  $\theta^r / r!$ (`Sweep.successor_limit`). Matching power-sum mixed moments
  against the independent stick process (`Sweep/PDRead.lean`,
  `Sweep/PDRows.lean`, `Sweep/PDAtoms.lean`, `Sweep/PDMatch.lean`) and using
  compactness of the nonincreasing unit simplex in $\ell^p$ for $p > 1$
  (`Sweep/PDPass.lean`, `Sweep/PDNorm.lean`) establish weak convergence in
  every $\ell^p$ ($p > 1$) to $\theta\,\mathrm{PD}(1)$ (`Sweep.ranked_limit`),
  together with the size-biased weak limit, uniform tail profile
  $T_{k, L} = \max(\theta - k/V, 0) + o(1)$, $L^p$ convergence for arbitrary
  $k_L \to \infty$ with $k_L / V \to 0$, and logarithmic expected cycle counts
  $\log(b/a)$ (`Sweep/LengthTest.lean`, `Sweep/LengthUniform.lean`,
  `Sweep/LengthWindow.lean`, `Sweep.cycle_length_law`). Combining the ordinary
  strong-coupling limits with the sliding weak-coupling window yields
  `Sweep.ordinary_separation` (`Sweep/OrdinaryEdge.lean`, `Sweep/OneWing.lean`,
  `Sweep/ExactEdges.lean`).

## 6. Individual-cycle winding, counterflow cancellation, and the isotropic limit $\kappa$

* **Linear lower bound and exact cancellation (`Sweep/FullSignal.lean` through `Sweep/WideBalance.lean`).**
  Distributing trial currents across all $k \ge s / (2 \sigma)$ time strips
  without assuming strip independence (`Sweep/Recut.lean`,
  `Sweep/UniformRoot.lean`, `Sweep/StripChance.lean`, `Sweep/RowEdge.lean`,
  `Sweep/StripForce.lean`, `Sweep/StripBill.lean`, `Sweep/StripLimit.lean`)
  yields $I_L / L \ge c s$, $J_L / L \le -c s$, and $J_L / I_L \to -1$
  (`Sweep.individual_winding`). Single-particle diagonal penalties and
  hop-tilted generating functions (`Sweep/Penalty.lean`, `Sweep/FixedLabel.lean`,
  `Sweep/ThreadSum.lean`, `Sweep/CountHops.lean`, `Sweep/HopMoment.lean`,
  `Sweep/WindingTag.lean`, `Sweep/BalanceDecay.lean`, `Sweep/LongBalance.lean`)
  establish singleton persistence (`Sweep.finite_cycles`), exponential
  suppression of short-cycle winding (`Sweep.short_winding`), and concentration
  of $I_L$ on exactly canceled balanced histories (`Sweep.opposite_winding`).
  Combining strip trial currents on a single macroscopic cycle gives
  `Sweep.macroscopic_winding` (`Sweep/DeckGain.lean`, `Sweep/DenseWatch.lean`,
  `Sweep/DeckLimit.lean`, `Sweep/MacroCut.lean`, `Sweep/LargeBalanced.lean`),
  while covering any compact exchange interval $[S, B]$ by finitely many dyadic
  bands upgrades the probability lower bound to a volume-independent $p(B) > 0$
  (`Sweep/WideCompact.lean`, `Sweep.winding_probability`).
* **Single-leg moments, current bounds, and subballistic decay (`Sweep/LegActivity.lean` through `Sweep/FlowReal.lean`).**
  Detaching one labeled particle from symmetrization yields the
  volume-independent exponential hop bound `Sweep.leg_moment` and subballistic
  decay $I_L / L^4, J_L / L^4 \to 0$ (`Sweep/LegDrift.lean`, `Sweep/LegLimit.lean`,
  `Sweep/LegError.lean`, `Sweep.subballistic_winding`). Block-triangular matrix
  exponentials give the all-parameter quadratic current bound for arbitrary
  subgroups (`Sweep/CurrentSign.lean`, `Sweep.current_bound`), while a
  projected real Golden–Thompson inequality gives the local Laplace bound
  (`Sweep/TraceCycle.lean`, `Sweep/TraceTest.lean`, `Sweep/CurrentTilt.lean`,
  `Sweep.current_laplace`), powering low-frequency 3D Green-energy moments and
  discrete divergence/Nash bounds (`Sweep/GreenEnergy.lean`,
  `Sweep/GreenWaves.lean`, `Sweep/FlowReal.lean`).
* **Exact growth exponents and macroscopic localization (`Sweep/MarkCash.lean` through `Sweep/SlotResult.lean`).**
  Applying marked-arc switch energy identities (`Sweep/PinUnconditional.lean`
  through `Sweep/SoftCross.lean`), removing small isolated components, and
  absorbing low-frequency cost via the current bounds yield
  $I_L / L \le (\lfloor \log_2 L \rfloor)^a$ (`Sweep/MarkCash.lean`,
  `Sweep/IsleAverage.lean`, `Sweep/CoilBill.lean`, `Sweep/BondBill.lean`,
  `Sweep/ShiftNormal.lean`, `Sweep/PiecePeak.lean`, `Sweep/ProbeLimit.lean`,
  `Sweep/ScaleBranch.lean`, `Sweep.winding_exponent`), second-moment growth
  exponent $2$ for $I_{2, L}$ via two-arc repair (`Sweep/CrossTotal.lean`,
  `Sweep/BypassRepair.lean`, `Sweep/GateRisk.lean`, `Sweep/GatherEstimate.lean`,
  `Sweep/TwinRead.lean`, `Sweep/MomentLimit.lean`, `Sweep/FourthGood.lean`,
  `Sweep.winding_square`), and localization of squared winding to macroscopic
  cycles (`Sweep/SlotLeg.lean`, `Sweep/MissedPlan.lean`, `Sweep/SlotLimit.lean`,
  `Sweep/SlotOptimize.lean`, `Sweep.winding_localization`).
* **Removal of logarithmic factors and finite-box Cauchy limit $\kappa$ (`Sweep/PoleLinear.lean`, `Sweep/DuoLimit.lean`, `Sweep/DuoWinding.lean`, `Sweep/GrainWedge.lean`, `Sweep/GrainResponse.lean`).**
  Triple-cube averaging of local currents, all-moment spatial connectivity
  bounds, dyadic flux duality, and substitution of the finite-volume adjoint
  update solution remove the logarithmic power to give $I_L / L \le A(v, g)$
  (`Sweep/FoldLimit.lean`, `Sweep/BandResult.lean`, `Sweep/KnotPrice.lean`,
  `Sweep/BlurResult.lean`, `Sweep/SpanResult.lean`, `Sweep/GroveSum.lean`,
  `Sweep/WickJoint.lean`, `Sweep/WaveResult.lean`, `Sweep/PoleCoercive.lean`,
  `Sweep/PoleResult.lean`, `Sweep.winding_linear`). Directly comparing two
  large integer boxes of arbitrary sides $L, P$ by conditioning on shared
  local records and stopping the monotone bounded increment of truncated
  adjoint gradients across finitely many radii (`Sweep/ProjectionPoints.lean`,
  `Sweep/GustRead.lean`, `Sweep/ViewerResult.lean`, `Sweep/WharfCompare.lean`,
  `Sweep/RationTest.lean`, `Sweep/SliceStop.lean`, `Sweep/DuoLimit.lean`)
  proves Cauchy convergence of $I_L / L$ along all integer $L \to \infty$
  without postulating an infinite-volume corrector; coordinate-swap symmetry
  (`Sweep/AxisHistory.lean`, `Sweep/DuoWinding.lean`) identifies the common
  isotropic limit $\kappa \ge c (2 v / g) > 0$ and $J_L / L \to -\kappa$ across
  all three axes (`Sweep.winding_limit`). Matching polynomial length-weighted
  winding moments $2 \kappa \theta^e / ((e + 1)(e + 2))$ on marked arcs
  (`Sweep/LaceResult.lean`, `Sweep/BeadLimit.lean`, `Sweep/BeadResidue.lean`,
  `Sweep/MintBound.lean`, `Sweep/MintLimit.lean`, `Sweep/GrainWeak.lean`,
  `Sweep/GrainUniform.lean`) establishes the uniform profile
  $\kappa \max(1 - \rho / \theta, 0)^2$ in the auxiliary verified theorem
  `Sweep.winding_profile` (`Sweep/GrainWedge.lean`), while
  [`Sweep/PhaseSet.lean`](../Sweep/PhaseSet.lean) through
  [`Sweep/PhaseCooling.lean`](../Sweep/PhaseCooling.lean) establish the
  auxiliary verified synthesis theorems `Sweep.single_sweep`,
  `Sweep.full_result`, and `Sweep.full_cooling`.
