module

public import Sweep.ChainRate

/-! # The difference between lazy and exact translation modes -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Sweep.Chain
set_option synthInstance.maxSize 512

variable {X : Type} [Fintype X] {K A : Matrix X X ℝ}
  {x y : X} {u v : X → ℝ} {n m j : ℕ}

variable {R T : Matrix X X ℝ} {d a e w : ℝ} {L Q : ℕ}

def window (Q L : ℕ) := 2*cutoff Q L

variable [NeZero L] {s : X → Site L} {b : Site L → X}

theorem Compare.coefficient (h : Compare K s b Q) (hd : 1/2 ≤ d) (he : d < 1) :
    |rate d ^ window Q L * drift X d - principal X d| ≤ 769 * (Q:ℝ)^3 / L := by
  have hq : (1:ℝ) ≤ Q := by exact_mod_cast h.1
  have hl : (1:ℝ) ≤ L := by exact_mod_cast NeZero.pos L
  have ht : ((window Q L:ℕ):ℝ) + 1 ≤ 769 * (Q:ℝ)^2 * (L:ℝ)^2 := by
    unfold window cutoff clock
    push_cast
    linarith only [one_le_mul_of_one_le_of_one_le (one_le_pow₀ (n := 2) hq)
      (one_le_pow₀ (n := 2) hl)]
  refine (drift_error X hd he _).trans ((mul_le_mul ht h.mass
    (by unfold unitMass; positivity) (by positivity)).trans_eq ?_)
  field_simp

theorem Compare.drift_sq (h : Compare K s b Q) (hd : 1/2 ≤ d) (he : d < 1) (q : X → ℂ) :
    ‖((rate d ^ window Q L * drift X d - principal X d:ℝ):ℂ) * ∑ x, q x‖ ^ 2 ≤
      769^2 * (Q:ℝ)^12 / L * budget s q := by
  have hq : (1:ℝ) ≤ Q := by exact_mod_cast h.1
  have hl : (1:ℝ) ≤ L := by exact_mod_cast NeZero.pos L
  have ht : ‖∑ x, q x‖ ^ 2 ≤ L * budget s q := by
    have hh := total_charge s q
    rw [Nat.cast_pow,div_le_iff₀ (by positivity)] at hh
    rw [← mul_le_mul_iff_right₀ (show 0 < (L:ℝ)^2 by positivity)]
    linarith only [hh]
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow]
  refine (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (h.coefficient hd he) 2) ht
    (sq_nonneg _) (by positivity)).trans ?_
  refine le_trans (b := 769^2 * (Q:ℝ)^6 / L * budget s q) (le_of_eq (by field_simp)) ?_
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq (by decide)) (by norm_num))
    (Nat.cast_nonneg L)) (budget_pos _ _)

end Sweep.Chain
