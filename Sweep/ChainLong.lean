module

public import Sweep.ChainSplit

/-! # Large-time trace estimate with the exact single-rate renewal coefficient -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Sweep.Chain
set_option synthInstance.maxSize 512

variable {X : Type} [Fintype X] {K A : Matrix X X ℝ}
  {x y : X} {u v : X → ℝ} {n m j : ℕ}

variable {R T : Matrix X X ℝ} {d a e w : ℝ} {L Q : ℕ}

variable [DecidableEq X] [NeZero L] {s : X → Site L} {b : Site L → X}

open Current

def longError (K R : Matrix X X ℝ) (d : ℝ) (Q L : ℕ) (q : X → ℂ) :=
  testTrace (R-1) q - principal X d * (∑ x, q x) - shortTrace K d (window Q L) q

def traceCost (Q L : ℕ) := (4100 * 512128^2 + 2 * 769^2) * (Q:ℝ)^12 / L

theorem Compare.long_bound (h : Compare K s b Q) (hk : Markov K)
    (hr : Renew d K R) (hd : 1/2 ≤ d) (he : d < 1) (q : X → ℂ) :
    ‖longError K R d Q L q‖^2 ≤ traceCost Q L * budget s q := by
  have hn : ‖((rate d ^ window Q L:ℝ):ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg
      (pow_nonneg (rate_mem hd he).1 _)]
    exact (rate_bound hd he _).2
  have ht : ‖((rate d ^ window Q L:ℝ):ℂ) * tail R (slow K ^ window Q L) d q‖^2 ≤
      2050 * 512128^2 * (Q:ℝ)^12 / L * budget s q := by
    rw [norm_mul]
    exact (pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (norm_nonneg _) hn) 2).trans
      (h.tail_sq hk (le_refl _) hr hd he q)
  rw [longError,hr.split hd]
  refine (norm_add_two _ _).trans ((add_le_add (mul_le_mul_of_nonneg_left ht zero_le_two)
    (mul_le_mul_of_nonneg_left (h.drift_sq hd he q) zero_le_two)).trans_eq ?_)
  unfold traceCost
  ring

theorem Compare.long_low (h : Compare K s b Q) (hk : Markov K)
    (hr : Renew d K R) (hd : 1/2 ≤ d) (he : d < 1) (q : X → ℂ)
    {t : ℝ} (ht : 0 < t) (hl : t ≤ L) :
    (∑ k ∈ low L t, green k * ‖longError K R d Q L (waveCharge s q k)‖^2) ≤
      traceCost Q L * (32008 * ((L^3:ℕ):ℝ) / t * budget s q) := by
  refine (sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
    (h.long_bound hk hr hd he (waveCharge s q k)) (green_pos k).le).trans ?_
  simp_rw [mul_left_comm (green _) (traceCost Q L),← mul_sum]
  exact mul_le_mul_of_nonneg_left (wave_budget s q ht hl) (by unfold traceCost; positivity)

end Sweep.Chain
