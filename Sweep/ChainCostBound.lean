module

public import Sweep.ChainDamped

/-! # Stationary mean square displacement throughout the diffusion window -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Sweep.Chain
set_option synthInstance.maxSize 512

variable {X : Type} [Fintype X] {K A : Matrix X X ℝ}
  {x y : X} {u v : X → ℝ} {n m j : ℕ}

variable {L Q : ℕ} [NeZero L] {s : X → Site L} {b : Site L → X}

theorem Compare.work (h : Compare K s b Q) (hk : Markov K) (q : X → ℝ)
    (hn : n ≤ window Q L) :
    cost K q n + level Q L n * Chain.square (carry K q n) ≤
      n * (43*allowance s q Q) := by
  induction n with
  | zero =>
    simp [cost,travel,carry,Chain.square,start,walk]
  | succ n ih =>
    refine (h.work_step hk q hn).trans ?_
    push_cast
    linarith only [ih (by omega)]

theorem Compare.cost_bound (h : Compare K s b Q) (hk : Markov K) (q : X → ℝ)
    (hn : n ≤ window Q L) : cost K q n ≤ n * (43 * allowance s q Q) := by
  have hl := (h.level_mem hn).1
  exact (le_add_of_nonneg_right (mul_nonneg (zero_le_one.trans hl) (square_pos _))).trans
    (h.work hk q hn)

variable [DecidableEq X]

theorem Compare.range_heat (h : Compare K s b Q) (hk : Markov K)
    {r : ℕ} (hr : 1 ≤ r) (hl : r ≤ L) (hj : 768 * Q^2 * r^2 ≤ j) (x y : X) :
    (slow K ^ j) x y ≤ 512128 * (Q:ℝ)^3 / (r:ℝ)^3 := by
  have ha : (1:ℝ) ≤ 256064 * (Q:ℝ)^3 :=
    one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by exact_mod_cast h.1))
  have hb : 1 ≤ 3*Q^2 := one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ h.1)
  have ht : 2 * clock (3*Q^2) r ≤ j := (le_of_eq (by unfold clock; ring)).trans hj
  exact ((h.nash hk).heat hk ha hb hr hl ht x y).trans_eq (by ring)

end Sweep.Chain
