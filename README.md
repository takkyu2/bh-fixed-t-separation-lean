# Strict Separation of Superfluid Stiffness and Macroscopic Exchange Cycles at Fixed Temperature in the Three-Dimensional Bose–Hubbard Model

This standalone Lean 4.36.0 / Mathlib v4.36.0 formalization proves that in the
standard three-dimensional single-orbital soft-core Bose–Hubbard model at unit
filling ($N = V = L^3$, arbitrary integer side lengths $L \ge 3$, no local
occupation cutoff), fixing any sufficiently low positive temperature
($v = \beta t \ge v_0$) and sweeping only the dimensionless repulsion
$g = U / t \ge 0$ strictly separates the upper endpoint of positive superfluid
stiffness from the upper endpoint of macroscopic Feynman permutation cycles.
Across a wide intermediate strong-coupling normal exchange-cycle interval
$G \le g \le 2 v / \sigma$, the equilibrium helicity modulus vanishes
($Y_L \to 0$) while the infinite-cycle mass $\theta \in [31/32, 1)$ survives,
the two-particle same-cycle probability converges to $\theta^2 / 2 \ge 961/2048$,
ranked normalized cycle lengths converge weakly in every $\ell^p$ ($1 < p < \infty$)
to $\theta\,\mathrm{PD}(1)$, and the per-cycle squared winding moment $I_L / L$
and ordered cross-winding moment $J_L / L$ converge isotropically along all
three axes to $\kappa > 0$ and $-\kappa$, with exponentially vanishing net
winding $I_L + J_L = \mathbb{E}[W_i^2] \le A \mathrm{e}^{-L}$.

[Independent specification](Challenge.lean) · [Proofs](Solution.lean) ·
[Proof guide](docs/Proof.md) · [Module guide](docs/Modules.md) ·
[Upstream reuse](docs/Reuse.md) · [Verification](docs/Verification.md) ·
[Metadata](formalization.yaml) · [Citation](CITATION.cff)

## Model, order of limits, and main results

Fix the hopping amplitude $t > 0$ as energy unit, set $v = \beta t > 0$, and
vary only the dimensionless on-site repulsion $g = U / t \ge 0$ (writing
$s = 2 v / g = 2 \beta t^2 / U$ for the dimensionless superexchange time when
$g > 0$). On the periodic simple cubic torus $\Lambda_L = (\mathbb{Z} / L\mathbb{Z})^3$
of arbitrary integer side length $L \ge 3$ ($V = L^3$), all $N = L^3$ labeled
particles range independently over $\Lambda_L$ with no occupation cutoff
($n_x \in \lbrace 0, 1, \dots, N \rbrace$). Before symmetrization, the
dimensionless Hamiltonian acting on labeled configurations
$x : \lbrace 0, \dots, N - 1 \rbrace \to \Lambda_L$ is

$$
H_L(g) = g \sum_{a \in \Lambda_L} \frac{n_a(x)(n_a(x) - 1)}{2} - \sum_{e} \mathrm{hop}_e,
$$

where the sum runs over all $6 L^3$ directed nearest-neighbor edges $e$ (which
have no double-counting for $L \ge 3$). Summing the labeled heat kernel over
every closing permutation $\sigma \in S_N$ and dividing by $N!$ projects onto
the full canonical symmetric sector:

$$
Z_L(v, g) = \frac{1}{N!} \sum_{\sigma \in S_N} \sum_{x} \mathrm{e}^{-v H_L(g)}(x, x \circ \sigma),
\qquad
\mathbb{P}_{L, v, g}(\sigma) = \frac{\sum_x \mathrm{e}^{-v H_L(g)}(x, x \circ \sigma)}{N!\, Z_L(v, g)}.
$$

Uniformizing the labeled heat kernel yields a strictly nonnegative probability
measure (`mass`) over closed particle-labeled path histories $h = (\sigma, x, w)$
whose permutation marginal is $`\mathbb{P}_{L, v, g}`$ (`Sweep.canonical`). Along
each coordinate axis $`i \in \lbrace 0, 1, 2 \rbrace`$, let $`W_i`$ denote the total
torus winding number and $`W_{C, i}`$ the integer winding of each cycle $C$ of
$\sigma$, with $`W_i = \sum_C W_{C, i}`$ and

$$
\mathbb{E}[W_i^2] = I_L + J_L,
\qquad
I_L = \mathbb{E}\!\left[\sum_C W_{C, i}^2\right],
\qquad
J_L = \mathbb{E}\!\left[\sum_{C \ne D} W_{C, i} W_{D, i}\right],
\qquad
Y_L = \frac{\mathbb{E}[W_i^2]}{v L} = \frac{L^2 F''_{i, L}(0)}{L^3},
$$

where $F_{i, L}(\varphi) = -v^{-1} \log \mathrm{Re}\, Z_{i, L}(\varphi)$ is the
dimensionless free energy under a uniform Peierls twist $\varphi / L$ per hop
along axis $i$ (`Sweep.response`). Write $P_{2, L}$ for the expected fraction
of distinct ordered label pairs lying in the same cycle of $\sigma$ and
$T_{k, L}$ for the expected fraction of labels lying in cycles of length
strictly greater than $k$.

**Order of limits.** Every thermodynamic quantity first fixes $(v, g)$ and
takes the infinite-volume limit along **all integers $L \to \infty$** (no parity
restriction and no $L$-dependent coupling):

$$
Y_+(v, g, i) = \limsup_{L \to \infty} Y_L,
\qquad
P_-(v, g) = \liminf_{L \to \infty} P_{2, L},
\qquad
\theta_+(v, g) = \inf_{k \in \mathbb{N}} \limsup_{L \to \infty} T_{k, L},
\qquad
\theta_-(v, g) = \inf_{k \in \mathbb{N}} \liminf_{L \to \infty} T_{k, L},
$$

so the cycle-length cutoff $k \to \infty$ is sent to infinity only after
$L \to \infty$ (moving cutoffs $k_L$ are quantified separately). Denote by
$u_Y$, $u_P$, and $u_\theta$ the suprema of nonnegative couplings $g \ge 0$ at
which $Y_L$, $P_{2, L}$, and the iterated limit $\lim_{k \to \infty} \lim_{L \to \infty} T_{k, L}$
exist as **ordinary** limits and are strictly positive.

| Physical phenomenon | Certified result at fixed $v = \beta t \ge v_0$ (universal $\sigma \ge 2048$, $G \ge 10^{19}$, $v_0 \ge 2^{45}$) |
| --- | --- |
| Strict endpoint separation | Along every axis $i$, $0 \le u_Y \le \sup\lbrace Y_+ > 0 \rbrace \le 10^{19} \le G < 2 v / \sigma \le u_P \le \sup\lbrace P_- > 0 \rbrace \le u_\theta = \sup\lbrace \theta_+ > 0 \rbrace \le 2 v / \log(9/7)$ (`ordinary_separation`, `fixed_temperature`, `three_phases`). In physical units ($t > 0$), $t \sup\lbrace Y_+ > 0 \rbrace < t u_P$. As $v \to \infty$, $\sup\lbrace P_- > 0 \rbrace / \sup\lbrace Y_+ > 0 \rbrace \to \infty$ (`cooling`). |
| Nonanalyticity at upper edges | At each fixed $v \ge v_0$ and axis $i$, $g \mapsto Y_+(v, g, i)$, $g \mapsto P_-(v, g)$, and $g \mapsto \theta_+(v, g)$ fail to be real-analytic at the suprema of their own positive sets (`nonanalytic_edges`). |
| Ideal and weak-coupling superfluid regimes | At $g = 0$ ($v \ge 2^{45}$), $\theta = 1 - \sum_{j = 0}^\infty Q_v(j) \in [31/32, 1)$, $Y_L \to 2 \theta$, $P_{2, L} \to \theta^2 / 2$, $I_L / L \to 2 v \theta$, and $J_L = 0$ for every $L$ (`ideal_endpoint`). On the sliding interval $2^{18} / v \le g \le 2^{-26}$ (and uniformly for all $L \ge 3$ on $[2^{-27}, 2^{-26}]$), $161/100 \le Y_L \le 2$ (`weak_phase`, `ordinary_separation`). |
| Intermediate strong-coupling normal exchange phase ($G \le g \le 2 v / \sigma$) | Stiffness and one-body correlations decay exponentially ($Y_L \to 0$), yet $\theta = \theta_- = \theta_+ \in [31/32, 1)$ is an ordinary iterated limit, $P_{2, L} \to \theta^2 / 2 \ge 961/2048$, moving-cutoff fractions $F_{k_L}$ above any $k_L \to \infty$ with $k_L / L^3 \to 0$ converge to $\theta$ in every $L^p$ ($p > 0$), $T_{k, L} = \max(\theta - k/V, 0) + o(1)$ uniformly for $k, L \ge M$, expected cycle counts in $(a V, b V]$ converge to $\log(b/a)$, $r$-sample successor permutations converge to $\theta^r / r!$, and ranked normalized cycle lengths converge weakly in every $\ell^p$ ($1 < p < \infty$) to $\theta\,\mathrm{PD}(1)$ (`ordinary_separation`, `pair_limit`, `cycle_length_law`, `successor_limit`, `ranked_limit`). |
| Individual-cycle winding and counterflow cancellation | Throughout a temperature-independent wedge $g \ge G$, $2 v / g \ge \sigma$, at each fixed $(v, g)$ there exists an isotropic finite coefficient $\kappa \ge c (2 v / g) > 0$ such that along all three axes $I_L / L \to \kappa$, $J_L / L \to -\kappa$, $(I_L - J_L)/(v L) \to 2 \kappa / v \ge 4 c / g$, while $0 \le \mathbb{E}[W_i^2] \le A \mathrm{e}^{-L}$ (`winding_limit`). Moreover, $I_{2, L} = \mathbb{E}[(\sum_C W_{C, i}^2)^2]$ has growth exponent $2$ (`winding_square`), non-macroscopic cycles carry negligible winding (`winding_localization`), and the verified auxiliary theorem `Sweep.winding_profile` gives uniform convergence of the macroscopic squared winding above $\rho V$ to $\kappa \max(1 - \rho / \theta, 0)^2$ for $0 \le \rho \le 1$. |
| High-repulsion localized regime ($`g \ge 2 v / \log(9/7)`$) | Both stiffness and infinite-cycle mass vanish ($Y_L \to 0$, $\theta_\pm = 0$), cycle-length tails decay exponentially ($T_{k, L} \le A \mathrm{e}^{-c k}$ for all $L \ge 3$), $P_{2, L} = O(1/V)$, and for all $L \ge 19$ both $I_L$ and $\mathbb{E}[W_i^2]$ decay exponentially in $L$ (`logarithmic`). |
| Relative Lebesgue measure and cooling | The measurable normal exchange set fills $[0, 2 v / \sigma]$ with relative Lebesgue measure tending to $1$ as $v \to \infty$ (`normal_intervals`, `Sweep.single_sweep`), and for every tolerance $\eta > 0$ choosing larger $(G, \sigma)$ yields $\theta \ge 1 - \eta$ and $P_- \ge 1/2 - \eta$ (`Sweep.full_result`, `Sweep.full_cooling`). |

### Scope, edge-case conventions, and open questions

* **Exact mathematical scope.** All threshold constants ($10^{19}$, $2^{45}$,
  $\sigma \ge 2048$, $`2 v / \log(9/7)`$) are rigorous sufficient bounds; no
  numerical phase-boundary estimate is assumed. The formalization does **not**
  prove uniqueness of the superfluid or cycle-percolation transition points,
  absence of re-entrance, exact location of the first vanishing point of $Y_+$
  starting from $g = 0$, ordinary convergence of $Y_L$ at intermediate weak
  couplings, specific moderate-temperature transitions (such as $v = 4$), or
  conditional winding distributions given exact integer cycle lengths.
* **Lean totalization conventions.** Physical lattice claims hold for $L \ge 3$
  (and $L \ge 19$ for the sharp $2 v / \log(9/7)$ winding-decay clause in
  `logarithmic`). In `Challenge.lean`, `pair` divides by $L^3(L^3 - 1)$
  (totalizing to $0$ at $L = 0, 1$, and giving the exact distinct-pair
  probability for all $L \ge 2$), `free` uses `Real.log (twistZ ...).re` (whose
  argument is proved strictly positive near $\varphi = 0$ with exact two-sided
  derivatives in `response`), and `PD3.pack` totalizes sequences outside $`\ell^p`$ to
  $0$ while `ranked_limit` separately verifies `Memℓp` for every finite
  permutation and every stick sample $u$, together with integrability inside
  `RankLimit` (every continuous real function on $\ell^p$ is automatically
  bounded on the compact set of nonincreasing nonnegative sequences with sum
  $\le 1$ for $p > 1$).

## Verified theorems

[`comparator.json`](comparator.json) specifies **39 comparison targets** in the
`Sweep` namespace checked by Lake Comparator. [`Challenge.lean`](Challenge.lean)
(640 physical lines, 34,345 bytes) imports only `Mathlib` and states all 39
targets with one intentional `:= by sorry` slot each.
[`Solution.lean`](Solution.lean) proves all 39 targets across 2,774 reachable
project modules without importing `Challenge.lean`, contains zero `sorry`
placeholders, and depends solely on Lean's three standard axioms (`propext`,
`Classical.choice`, and `Quot.sound`).

In addition, four synthesis theorems inside `Solution`'s verified dependency
closure—[`Sweep.single_sweep`](Sweep/Isothermal.lean#L21),
[`Sweep.full_result`](Sweep/PhaseFull.lean#L20),
[`Sweep.full_cooling`](Sweep/PhaseCooling.lean#L16), and
[`Sweep.winding_profile`](Sweep/GrainWedge.lean#L20)—are directly consumed by
`Sweep.cooling` and `Sweep.winding_limit` and individually audited in
[`docs/verification/axioms.log`](docs/verification/axioms.log) (all depending
solely on the same three standard axioms), though they are not listed as
separate entries in `comparator.json`.

| Theorem in `Challenge.lean` | Summary | Proof |
| --- | --- | --- |
| [`Sweep.canonical`](Challenge.lean#L175) | Site count $L^3$, fixed particle number $N = L^3$, unrestricted single-site occupancy, strict positivity of $Z_L$, normalized permutation law, nonnegative normalized path measure `mass` recovering `law` as marginal, and $\sum_n 4^n \mathbb{P}(\text{len}=n) < \infty$. | [Solution.lean](Solution.lean#L49) |
| [`Sweep.response`](Challenge.lean#L186) | Lifted cycle displacement $= L W_{C, i}$, $\sum_C W_{C, i} = W_i$, cosine characteristic series for `twistZ`, decomposition $I_L + J_L = \mathbb{E}[W_i^2]$, and exact two-sided first and second twist derivatives of `free` yielding $Y_L = L^2 F''(0) / L^3$. | [Solution.lean](Solution.lean#L66) |
| [`Sweep.exchange_mass`](Challenge.lean#L197) | Finite-volume identity $\sum_{k < V} T_{k, L} = 1 + (V - 1) P_{2, L}$, tail bound $P_{2, L} \le T_{k, L} + k / V$, monotone convergence to $\theta_\pm$, and ordering $P_- \le \theta_- \le \theta_+$, $\limsup P_{2, L} \le \theta_+$. | [Solution.lean](Solution.lean#L80) |
| [`Sweep.weak_phase`](Challenge.lean#L206) | For $v \ge 2^{45}$ and $g \in [2^{-27}, 2^{-26}]$, uniform bounds $161/100 \le Y_L \le 2$ for all $L \ge 3$ and all axes, giving $\liminf Y_L \ge 161/100$ and $g \in \mathrm{sf}(v, i)$. | [Solution.lean](Solution.lean#L91) |
| [`Sweep.strong_phase`](Challenge.lean#L210) | For $v \ge 1, g \ge 10^{19}$, exponential decay of one-body correlations and $Y_L \to 0$; for $v \ge v_0$ and $g \ge 384 v$, $T_{k, L} \le C \mathrm{e}^{-k/4}$, $P_{2, L} \le 5 C / V$, $\theta_\pm = 0$; for $g \ge 480 v$, $I_L + \mathbb{E}[W_i^2] \le A \mathrm{e}^{-L/40}$. | [Solution.lean](Solution.lean#L96) |
| [`Sweep.logarithmic`](Challenge.lean#L226) | Sharp high-repulsion cutoff $g \ge 2 v / \log(9/7)$ ($v \ge v_0$): uniform $T_{k, L} \le A \mathrm{e}^{-c k}$ and $P_{2, L} \le (A/(1 - \mathrm{e}^{-c}))/V$ for all $L \ge 3$, $\theta_\pm = 0$, $P_{2, L} \to 0$, $Y_L \to 0$, and $I_L + \mathbb{E}[W_i^2] \le C \mathrm{e}^{-d L}$ for all $L \ge 19$. | [Solution.lean](Solution.lean#L117) |
| [`Sweep.three_phases`](Challenge.lean#L237) | Common constants $(\sigma, G, v_0, p, A, c)$ simultaneously realizing weak-coupling stiffness, strict endpoint ordering, normal exchange phase on $[G, 2 v / \sigma]$ with $P_- \ge p$ and $\theta_- \ge 31/32$, and exponential tails for $g \ge 2 v / \log(9/7)$. | [Solution.lean](Solution.lean#L135) |
| [`Sweep.individual_winding`](Challenge.lean#L254) | Temperature-independent strong-exchange wedge $g \ge G$, $2 v / g \ge \sigma$: eventually $I_L / L \ge c s$, $J_L / L \le -c s$, $(I_L - J_L)/(v L) \ge 4 c / g$, $0 \le \mathbb{E}[W_i^2] \le A \mathrm{e}^{-L}$, $Y_L \to 0$, and $J_L / I_L \to -1$. | [Solution.lean](Solution.lean#L153) |
| [`Sweep.finite_cycles`](Challenge.lean#L265) | At all $v, g \ge 0$ and $L \ge 3$, singleton cycles retain expected mass at least $x = (1 + \mathrm{e}^{2 v g + 6 v})^{-1} > 0$, forcing $T_{1, L} \le 1 - x$ and $\theta_+ \le 1 - x < 1$. | [Solution.lean](Solution.lean#L165) |
| [`Sweep.short_winding`](Challenge.lean#L269) | At all $v > 0, g \ge 0$ with $d = 2 v g + 6 v \mathrm{e}^3$, eventually cycles of length $< L / d$ contribute at most $\mathrm{e}^{-L/2}$ to $I_L$, and $I_L \le (d L^2)^2 + \mathrm{e}^{-L/2}$. | [Solution.lean](Solution.lean#L170) |
| [`Sweep.opposite_winding`](Challenge.lean#L275) | On the strong-exchange wedge, histories with exact cancellation $W_i = 0$, simultaneous positive and negative winding cycles, and $L \lvert W_{C, i} \rvert \le d \lvert C \rvert$ for every cycle retain all of $I_L$ up to $\mathrm{e}^{-L/2}$ and have probability $\ge c s / (d^2 L^3)$. | [Solution.lean](Solution.lean#L177) |
| [`Sweep.fixed_temperature`](Challenge.lean#L285) | Strict separation of positive-set suprema $2^{-26} \le \sup\lbrace Y_+ > 0 \rbrace \le 10^{19} < 2 v / S \le \sup\lbrace P_- > 0 \rbrace \le \sup\lbrace \theta_+ > 0 \rbrace \le 2 v / \log(9/7)$ for all $v \ge v_0$, including physical-unit scaling by $t > 0$. | [Solution.lean](Solution.lean#L188) |
| [`Sweep.normal_intervals`](Challenge.lean#L293) | Measurability of `normal v i`, relative Lebesgue measure $\lvert \mathrm{normal}(v, i) \cap [0, 2 v / S] \rvert / (2 v / S) \to 1$ as $v \to \infty$, and uniform bounds across every compact exchange band $[2 v / B, 2 v / S]$ ($B \ge S$). | [Solution.lean](Solution.lean#L201) |
| [`Sweep.common_mass`](Challenge.lean#L307) | Temperature-independent $(G, \sigma, v_0)$ with $T_{L^2, L} \ge 31/32$ holding uniformly over all $v \ge v_0$ and $g \in [G, 2 v / \sigma]$ for all sufficiently large $L$, alongside $Y_L \to 0$. | [Solution.lean](Solution.lean#L217) |
| [`Sweep.logarithmic_mass`](Challenge.lean#L314) | Uniform finite-volume lower bounds $T_{\lfloor V / d \rfloor, L} \ge 31/32$ and $P_{2, L} \ge 31 / (64 d)$ with $d = A (\lfloor \log_2 L \rfloor + 1)$ simultaneously for all $v \ge v_0$ and $g \in [G, 2 v / \sigma]$. | [Solution.lean](Solution.lean#L225) |
| [`Sweep.cooling`](Challenge.lean#L321) | Divergence of the endpoint ratio $\sup\lbrace P_- > 0 \rbrace / \sup\lbrace Y_+ > 0 \rbrace \to \infty$ as $v \to \infty$ along each coordinate axis. | [Solution.lean](Solution.lean#L233) |
| [`Sweep.ideal_endpoint`](Challenge.lean#L324) | Exact evaluation at $g = 0$ ($v \ge 2^{45}$): summable 3D heat-kernel series `idealTerm`, $\theta = \theta_- = \theta_+ = \mathrm{idealMass}(v) \in [31/32, 1)$, ordinary fixed- and moving-cutoff limits, $P_{2, L} \to \theta^2 / 2$, $Y_L \to 2 \theta$, $I_L / L \to 2 v \theta$, and $J_L = 0$ for every $L$. | [Solution.lean](Solution.lean#L237) |
| [`Sweep.macroscopic_winding`](Challenge.lean#L337) | On the strong-exchange wedge, cycles simultaneously satisfying $\lvert C \rvert \ge \rho V$ and $W_{C, i}^2 \ge c \rho s L$ under exact cancellation already contribute at least $c s L$ to $I_L$, with probability $\ge c s / (d^2 L^3)$. | [Solution.lean](Solution.lean#L251) |
| [`Sweep.winding_probability`](Challenge.lean#L348) | On every compact exchange band $[2 v / B, 2 v / S]$, volume-independent positive probability $p(B) > 0$ for the simultaneous exact-cancellation, macroscopic-cycle, and $\sqrt{s L}$-winding event. | [Solution.lean](Solution.lean#L263) |
| [`Sweep.ordinary_mass`](Challenge.lean#L356) | For every $v \ge 1$ and $g \ge 10^{19}$, every fixed cutoff $k$ has an ordinary thermodynamic limit $f(k) = \lim_L T_{k, L}$, with $f(k) \to \theta_- = \theta_+$ as $k \to \infty$. | [Solution.lean](Solution.lean#L272) |
| [`Sweep.moving_cutoff`](Challenge.lean#L360) | On the strong-exchange wedge, $T_{L^2, L} \to \theta \in [31/32, 1)$ and $T_{k_L, L} \to \theta$ for every diverging sequence $k_L \to \infty$ satisfying $k_L^p L \le V^p$ eventually for some integer $p \ge 1$. | [Solution.lean](Solution.lean#L277) |
| [`Sweep.strong_concentration`](Challenge.lean#L369) | For every $v \ge 1$ and $g \ge 10^{19}$, $\limsup P_{2, L} \le \theta^2$ and the variance of the cycle-mass fraction above any fixed $k$ vanishes as $L \to \infty$. | [Solution.lean](Solution.lean#L287) |
| [`Sweep.moving_concentration`](Challenge.lean#L374) | On the strong-exchange wedge, the random mass fraction above $L^2$ (or any $k_L \to \infty$ with $k_L^q L \le V^q$ eventually) converges to $\theta$ in $L^p$ for every fixed real $p > 0$. | [Solution.lean](Solution.lean#L293) |
| [`Sweep.pair_half_bound`](Challenge.lean#L387) | On the strong-exchange wedge, $p \le P_- \le \limsup P_{2, L} \le \theta^2 / 2$ with $\theta \in [31/32, 1)$. | [Solution.lean](Solution.lean#L307) |
| [`Sweep.pair_limit`](Challenge.lean#L393) | On the strong-exchange wedge, exact ordinary convergence $P_{2, L} \to \theta^2 / 2 \ge 961 / 2048$ with $\theta \in [31/32, 1)$. | [Solution.lean](Solution.lean#L314) |
| [`Sweep.successor_limit`](Challenge.lean#L414) | On the strong-exchange wedge, for every fixed sample size $r \ge 0$ and permutation $\tau \in S_r$, the joint probability that $r$ uniformly sampled labels are distinct, lie on cycles $> L^2$, and induce successor permutation $\tau$ converges to $\theta^r / r!$. | [Solution.lean](Solution.lean#L322) |
| [`Sweep.ranked_limit`](Challenge.lean#L476) | Finite-box normalization of `ranked`, almost-sure unit mass of `PD3.pd`, $\ell^p$ membership for every $p > 1$, and weak convergence of ranked normalized cycle lengths in $\ell^p$ to $\theta\,\mathrm{PD}(1)$ across the strong-exchange wedge. | [Solution.lean](Solution.lean#L330) |
| [`Sweep.ordinary_separation`](Challenge.lean#L497) | Unified flagship fixed-temperature theorem combining ordinary-limit endpoint separation ($u_Y < u_P \le u_\theta$), sliding weak-coupling stiffness on $[2^{18}/v, 2^{-26}]$, ordinary limits for $g \ge G$, full intermediate-phase law ($\theta$, $P_{2, L} \to \theta^2/2$, $L^p$ concentration, $\theta\,\mathrm{PD}(1)$, $I_L/L \ge c s$, $J_L/I_L \to -1$, $Y_L \to 0$) on $[G, 2 v / \sigma]$, and exponential tails plus winding decay for $g \ge 2 v / \log(9/7)$. | [Solution.lean](Solution.lean#L343) |
| [`Sweep.leg_moment`](Challenge.lean#L535) | Volume- and cycle-length-independent exponential hop moment $\mathbb{E}[\mathrm{e}^{3 H_j}] \le 2 \exp(2 v g + 6 v \mathrm{e}^3)$ for any single particle label $j$ at all $L \in \mathbb{N}$ and $v, g \ge 0$. | [Solution.lean](Solution.lean#L382) |
| [`Sweep.subballistic_winding`](Challenge.lean#L541) | On the strong-exchange wedge, eventual $I_L / L \ge c (2 v / g)$ alongside subballistic upper decay $I_L / L^4 \to 0$ and $J_L / L^4 \to 0$. | [Solution.lean](Solution.lean#L389) |
| [`Sweep.cycle_length_law`](Challenge.lean#L548) | On the strong-exchange wedge, size-biased weak limit $(1 - \theta) \varphi(0) + \int_0^\theta \varphi(x)\,\mathrm{d}x$, uniform tail law $\lvert T_{k, L} - \max(\theta - k/V, 0) \rvert < \varepsilon$ for $k, L \ge M$, $L^p$ convergence for arbitrary $k_L \to \infty$ with $k_L / V \to 0$, and expected cycle count $\to \log(b/a)$ in $(a V, b V]$ for $0 < a \le b \le \theta$. | [Solution.lean](Solution.lean#L397) |
| [`Sweep.nonanalytic_edges`](Challenge.lean#L569) | For every fixed $v \ge v_0$ and axis $i$, nonanalyticity of $Y_+(v, \cdot, i)$, $P_-(v, \cdot)$, and $\theta_+(v, \cdot)$ at the suprema of their own positive sets. | [Solution.lean](Solution.lean#L419) |
| [`Sweep.current_bound`](Challenge.lean#L577) | Exact finite-volume quadratic bound on integrated antisymmetric label-weighted currents for all $L \ge 1$ and $v, g \ge 0$, both unconditionally and restricted to any subgroup $S \le S_N$. | [Solution.lean](Solution.lean#L428) |
| [`Sweep.current_laplace`](Challenge.lean#L587) | For each $v \ge 1, g \ge 10^{19}$, finite-volume Laplace bound $\mathbb{E}[\exp(\sum z_e)] \le \exp(C v \sum_e z_e^2)$ for all edge-antisymmetric $z$ with $v \sum_e z_e^2 \le 1$ and all sufficiently large $L$. | [Solution.lean](Solution.lean#L440) |
| [`Sweep.winding_exponent`](Challenge.lean#L594) | On the strong-exchange wedge, polylogarithmic upper bound $I_L / L \le (\lfloor \log_2 L \rfloor)^a$, exact growth exponent $\log I_L / \log L \to 1$ and $\log(-J_L) / \log L \to 1$, and $I_L / L^{1 + \delta}, J_L / L^{1 + \delta} \to 0$ for every $\delta > 0$. | [Solution.lean](Solution.lean#L448) |
| [`Sweep.winding_square`](Challenge.lean#L606) | On the strong-exchange wedge, $(c s L)^2 \le I_L^2 \le I_{2, L} \le L^2 (\lfloor \log_2 L \rfloor)^a$ and exact second-moment exponent $\log I_{2, L} / \log L \to 2$. | [Solution.lean](Solution.lean#L461) |
| [`Sweep.winding_localization`](Challenge.lean#L613) | On the strong-exchange wedge, $(I_L - \mathrm{macroI}(\rho)) / L \le (\lfloor \log_2 L \rfloor)^a (L^{-1/2} + \rho)$, so $\mathrm{macroI}(\rho_L) / I_L \to 1$ whenever $\rho_L (\lfloor \log_2 L \rfloor)^a \to 0$. | [Solution.lean](Solution.lean#L469) |
| [`Sweep.winding_linear`](Challenge.lean#L624) | Removal of the logarithmic factor: on the strong-exchange wedge, at each fixed $(v, g)$ there exists $A(v, g) > 0$ such that $c s \le -J_L / L \le I_L / L \le A(v, g)$ eventually along all three axes. | [Solution.lean](Solution.lean#L481) |
| [`Sweep.winding_limit`](Challenge.lean#L630) | Exact isotropic thermodynamic winding limit: on the strong-exchange wedge, at each fixed $(v, g)$ there exists $\kappa \ge c (2 v / g) > 0$ such that $I_L / L \to \kappa$, $J_L / L \to -\kappa$, $(I_L - J_L)/(v L) \to 2 \kappa / v \ge 4 c / g$, and $Y_L \to 0$ along all three axes while $\mathbb{E}[W_i^2] \le A \mathrm{e}^{-L}$. | [Solution.lean](Solution.lean#L488) |

## Reading the specification

| Section of `Challenge.lean` | Key definitions |
| --- | --- |
| [Lattice, labeled Hamiltonian, and permutation law](Challenge.lean#L22) | `Axis`, `Site`, `Edge`, `Label`, `Config`, `Perm`, `ahead`, `src`, `dst`, `occ`, `pairs`, `hop`, `H`, `seam`, `Z`, `law`, `orbit`, `cycles`, `pair`, `fraction`, `P₂`, `tail`. |
| [Uniformized path measure and winding moments](Challenge.lean#L62) | `shift`, `rate`, `advance`, `weight`, `mass`, `signStep`, `crossing`, `W`, `WC`, `total`, `I`, `I2`, `J`, `Y`. |
| [Thermodynamic limits, positive sets, and twist response](Challenge.lean#L96) | `Yplus`, `Pminus`, `θplus`, `θminus`, `sf`, `macroscopic`, `infiniteCycles`, `normal`, `twisted`, `twistZ`, `free`, `displacement`, `separation`, `oneBody`. |
| [Balanced cancellation, ideal endpoint, and macroscopic winding](Challenge.lean#L132) | `balanced`, `balanceProb`, `retained`, `shortI`, `idealTerm`, `idealMass`, `selected`, `macroPart`, `macroI`, `macroKept`, `macroProb`. |
| [Successor readings, Poisson–Dirichlet stick process, and ordinary edges](Challenge.lean#L401) | `follows`, `reading`, `nextLaw`, `PD3.Sticks`, `PD3.sticks`, `PD3.piece`, `PD3.descending`, `PD3.pd`, `PD3.pack`, `representative`, `atom`, `ranked`, `RankLimit`, `positiveLimit`, `ordinaryCycles`. |

## Proof overview

1. **Weak-coupling stiffness, strong-coupling charge decay, and the sharp $2 v / \log(9/7)$ cutoff.**
   In the weak-coupling regime, `Sweep/Weak.lean` bridges the labeled canonical
   ensemble to the occupation-number stiffness bounds of `BH/Winding.lean`,
   yielding $161/100 \le Y_L \le 2$ on $[2^{18}/v, 2^{-26}]$. At $g = 0$,
   `Sweep/IdealEndpoint.lean` diagonalizes the labeled heat kernel in the plane-wave
   basis to evaluate the exact 3D heat-kernel series `idealTerm` and show $J_L = 0$.
   In the strong-coupling regime, `Mott/Capped.lean` and five generalized `Mott/`
   modules fix the per-hop logarithmic charge cost to establish exponential
   decay of one-body correlations and $Y_L$ for all $v \ge 1, g \ge 10^{19}$.
   For $g \ge 2 v / \log(9/7)$, `Sweep/ActiveBonds.lean` through
   `Sweep/SharpFreeze.lean` isolate true particle-swapping two-hop bonds and
   apply a kernel-checked 2,358-row cubic geodesic transfer witness
   (`Sweep/GeoData.lean`, generated offline by `scripts/geodesic.py` and verified
   directly in Lean) to prove exponential decay of $T_{k, L}$, $I_L$, and
   $\mathbb{E}[W_i^2]$.
2. **Temperature-independent normal exchange phase, multi-strip pair lower bounds, and endpoint separation.**
   Decomposing the exchange time $s = 2 v / g$ into $k$ strips of width in
   $[\sigma, 2 \sigma]$ yields uniform finite-volume cycle-mass bounds above
   $L^2$ (`Sweep/CommonMass.lean`) and $\lfloor V / (A(1 + \lfloor \log_2 L \rfloor)) \rfloor$
   (`Sweep/LogWindow.lean`), while a stacked multi-strip canonical construction
   (`Sweep/Stack.lean` through `Sweep/FullPair.lean`) proves a $k$-independent
   lower bound $P_- \ge p > 0$ throughout $G \le g \le 2 v / \sigma$. Combining
   the three regimes gives `three_phases`, `fixed_temperature`, `normal_intervals`,
   `cooling`, and nonanalyticity at all three upper endpoints via isolated-zero
   rigidity (`Sweep/Singular.lean`).
3. **Ordinary limits, concentration, exact pair limit $\theta^2 / 2$, and $\theta\,\mathrm{PD}(1)$ convergence.**
   Disintegrating fixed-length cycles into a fixed-charge canonical background
   and comparing finite boxes via canonical projection gives ordinary limits
   $\lim_L T_{k, L}$ and variance concentration for all $v \ge 1, g \ge 10^{19}$
   (`Sweep/OrdinaryMass.lean`, `Sweep/StrongMass.lean`). Controlling
   intermediate cycle lengths between fixed cutoffs and $L^2$ yields $L^p$
   convergence at moving cutoffs (`Sweep/SquareMass.lean`), while two-site
   switching drift and color-propagating parcel comparisons prove both upper
   and lower bounds on $P_{2, L}$, pinning $P_{2, L} \to \theta^2 / 2$
   (`Sweep/TicketResult.lean`, `Sweep/ParcelResult.lean`). Extending spatial
   comparison to arbitrary finite $r$-tuples of cycle segments yields the
   successor permutation law $\theta^r / r!$ (`Sweep/SampleResult.lean`),
   weak convergence in every $\ell^p$ ($p > 1$) to $\theta\,\mathrm{PD}(1)$
   (`Sweep/PDResult.lean`), and the uniform cycle-length law and logarithmic
   cycle counts (`Sweep/LengthResult.lean`).
4. **Current estimates, exact winding exponents, removal of logarithmic factors, and the isotropic limit $\kappa$.**
   Multi-strip trial currents yield $I_L / L \ge c s$ and exact-cancellation
   counterflow bounds (`Sweep/CommonWinding.lean`, `Sweep/LongBalance.lean`,
   `Sweep/LargeBalanced.lean`, `Sweep/WideBalance.lean`), while single-label
   exponential hop moments (`Sweep/LegResult.lean`) and antisymmetric current
   quadratic and Golden–Thompson Laplace bounds (`Sweep/CurrentEstimate.lean`,
   `Sweep/CurrentBall.lean`) control low-frequency current energy. Marked-arc
   switch identities and discrete divergence/Nash estimates establish exact
   exponents $1$ for $I_L, -J_L$ (`Sweep/ScaleResult.lean`) and $2$ for $I_{2, L}$
   (`Sweep/FourthResult.lean`) plus localization to macroscopic cycles
   (`Sweep/SlotResult.lean`). Triple-averaged dyadic flux duality removes the
   logarithmic factor (`Sweep/PoleLinear.lean`), finite-box comparison of
   truncated conditional adjoint gradients establishes the Cauchy property of
   $I_L / L$ along all integer $L \to \infty$ without constructing an
   infinite-volume corrector (`Sweep/DuoLimit.lean`, `Sweep/DuoWinding.lean`),
   and polynomial moment matching on marked arcs derives the uniform profile
   $\kappa \max(1 - \rho / \theta, 0)^2$ (`Sweep/GrainWedge.lean`,
   `Sweep/GrainResponse.lean`).

See [`docs/Proof.md`](docs/Proof.md) for the detailed mathematical guide,
[`docs/Modules.md`](docs/Modules.md) for the 2,775-file module architecture,
and [`docs/Reuse.md`](docs/Reuse.md) for exact upstream provenance.

## Verification

Offline integrity, metadata, Palomar contract, reachability, non-comment Lean
invariance, and manifest checks (no Lean installation required):

```sh
python3 -B scripts/check.py --manifest
```

The recorded Linux `x86_64` verification (Lean 4.36.0, Mathlib v4.36.0, Lean
default kernel, and `con-ron --jobs=2 --verified` accepting all 95,073 exported
declarations across all 39 targets and 4 auxiliary synthesis theorems with zero
build warnings and zero `sorry` placeholders in `Solution`) and full
reproduction commands are documented in [`docs/Verification.md`](docs/Verification.md).

## License

Licensed under the [Apache License, Version 2.0](LICENSE).
