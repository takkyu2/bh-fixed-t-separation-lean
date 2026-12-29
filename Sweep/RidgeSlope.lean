module

public import Sweep.SpaceGreen

/-! # Summing local square functions over dyadic spatial scales -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Sweep.Chain
set_option synthInstance.maxSize 512

open Current
open Mott (separation sep_triangle sep_symm sep_self)
variable {L R T : ℕ} [NeZero L] {a b c : Site L} {f : Site L → ℝ}

variable {D : ℕ}

def slope (D : ℕ) (f : Site L → ℝ) (x : Site L) :=
  (1/(L:ℝ))^2 * (f x)^2 + ∑ i ∈ range (D+3), 4 * charge (2^i) f x / ((2:ℝ)^i)^2

omit [NeZero L] in
theorem slope_pos (D : ℕ) (f : Site L → ℝ) (x : Site L) : 0 ≤ slope D f x := by
  refine add_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (sum_nonneg fun i _ => ?_)
  have := charge_pos (2^i) f x
  positivity

theorem slope_value (D : ℕ) (f : Site L → ℝ) (x : Site L) :
    (f x)^2 ≤ (L:ℝ)^2 * slope D f x := by
  rw [slope,mul_add,← mul_assoc,← mul_pow,mul_one_div,div_self (side_pos L).ne',one_pow,one_mul]
  apply le_add_of_nonneg_right
  refine mul_nonneg (sq_nonneg _) (sum_nonneg fun i _ => ?_)
  have := charge_pos (2^i) f x
  positivity

theorem slope_sum (D : ℕ) (f : Site L → ℝ) :
    ∑ x, slope D f x ≤ 1024001 * ((D:ℝ)+3) * testSize f := by
  simp only [slope,sum_add_distrib,← mul_sum]
  rw [sum_comm (s := univ) (t := range (D+3))]
  have hh (i : ℕ) :
      ∑ x, 4 * charge (2^i) f x / ((2:ℝ)^i)^2 ≤ 1024000 * testSize f := by
    rw [← sum_div,← mul_sum,div_le_iff₀ (by positivity)]
    have h := charge_sum (R := 2^i) (by positivity) f
    push_cast at h
    linarith only [h]
  have he := sum_le_sum (s := range (D+3)) fun i _ => hh i
  rw [sum_const,nsmul_eq_mul,card_range] at he
  push_cast at he
  change (1/(L:ℝ))^2 * square f + _ ≤ _
  have hu : (1/(L:ℝ))^2 * square f ≤ testSize f := le_add_of_nonneg_right (grid_pos f)
  have hn := test_nonneg f
  linarith only [hu,he,hn,mul_nonneg (Nat.cast_nonneg D) hn]

end Sweep.Chain
