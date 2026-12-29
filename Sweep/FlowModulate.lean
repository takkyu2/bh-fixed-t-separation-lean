module

public import Sweep.FlowNorm

/-! # Shifted charges and the summed low-frequency transport estimate -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep.Current

open Bose ComplexConjugate
variable {L : ℕ} [NeZero L] {k l x y : Site L} {R : ℝ}


def modulate (f : Site L → ℂ) (k x : Site L) := f x * wave x k

theorem shift_neg (f : Site L → ℂ) (k : Site L) :
    neg (modulate f k) =
      (∑ q, green (q-k) * ‖spectrum f q‖ ^ 2) / ((L^3:ℕ):ℝ) := by
  rw [neg,← Equiv.sum_comp (Equiv.subRight k)]
  refine congrArg (· / _) (sum_congr rfl fun q _ => ?_)
  change green (q-k) * ‖spectrum (fun x => f x * wave x k) (q-k)‖ ^ 2 = _
  rw [shift_spectrum,sub_add_cancel]

theorem sum_modulate (hr : 0 < R) (hl : R ≤ L) (f : Site L → ℂ) :
    (∑ k ∈ low L R, green k * neg (modulate f k)) ≤
      32008 * ((L^3:ℕ):ℝ) / R * neg f := by
  simp only [shift_neg]
  simp only [neg,← mul_div_assoc,← sum_div,mul_sum]
  conv_lhs => lhs; rw [sum_comm]
  refine div_le_div_of_nonneg_right (sum_le_sum fun q _ => ?_) (by positivity)
  simp only [← mul_assoc,← sum_mul]
  exact mul_le_mul_of_nonneg_right (convolution hr hl q) (sq_nonneg _)

theorem sum_transport (hr : 0 < R) (hl : R ≤ L) (f : Site L → ℂ) :
    (∑ k ∈ low L R, green k * ∑ i, ∑ x, ‖transport (modulate f k) i x‖ ^ 2) ≤
      64016 * ((L^3:ℕ):ℝ) / R * neg f := by
  refine (sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (transport_bound _) (green_pos k).le).trans ?_
  simp_rw [mul_left_comm (green _) 2,← mul_sum]
  exact (mul_le_mul_of_nonneg_left (sum_modulate hr hl f) zero_le_two).trans_eq (by ring)

theorem origin_control (f : Site L → ℂ) :
    (L:ℝ)^2 * ‖∑ x, f x‖ ^ 2 / ((L^3:ℕ):ℝ) ≤ neg f := by
  have hz : green (0 : Site L) = (L:ℝ)^2 := by simp [green,delta,gap,angle]
  have hh : spectrum f 0 = ∑ x, f x := by simp [spectrum,wave_zero]
  rw [← hz,← hh,neg]
  exact div_le_div_of_nonneg_right (single_le_sum
    (f := fun k => green k * ‖spectrum f k‖ ^ 2)
    (fun k _ => mul_nonneg (green_pos _).le (sq_nonneg _)) (mem_univ _)) (by positivity)

end Sweep.Current
