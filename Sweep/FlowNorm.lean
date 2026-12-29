module

public import Sweep.FlowPoisson

/-! # The energy of the torus transport and its bound by the regularized Green norm -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep.Current

open Bose ComplexConjugate
variable {L : ℕ} [NeZero L] {k l x y : Site L} {R : ℝ}


def neg (f : Site L → ℂ) := (∑ k, green k * ‖spectrum f k‖ ^ 2) / ((L^3:ℕ):ℝ)

theorem gradient_energy (f : Site L → ℂ) :
    ∑ i, ∑ x, ‖gradient f i x‖ ^ 2 =
      (∑ k, gap k * ‖spectrum f k‖ ^ 2) / ((L^3:ℕ):ℝ) := by
  simp_rw [parseval (gradient f _),gradient_symbol,norm_mul,mul_pow,Complex.norm_conj]
  rw [← sum_div,sum_comm]
  simp only [← sum_mul,step_square]

theorem transport_energy (f : Site L → ℂ) :
    ∑ i, ∑ x, ‖transport f i x‖ ^ 2 =
      (∑ k, (gap k)⁻¹ * ‖spectrum f k‖ ^ 2) / ((L^3:ℕ):ℝ) := by
  rw [transport,gradient_energy,potential,reconstruct]
  refine congrArg (· / _) (sum_congr rfl fun k _ => ?_)
  rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (gap_nn k),
    mul_pow,← mul_assoc,sq ((gap k)⁻¹)]
  by_cases hk : gap k = 0
  · simp [hk]
  rw [← mul_assoc (gap k),mul_inv_cancel₀ hk,one_mul]

theorem transport_bound (f : Site L → ℂ) :
    ∑ i, ∑ x, ‖transport f i x‖ ^ 2 ≤ 2 * neg f := by
  rw [transport_energy,neg,← mul_div_assoc,mul_sum]
  refine div_le_div_of_nonneg_right (sum_le_sum fun k _ => ?_) (by positivity)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (inv_gap_green k) (sq_nonneg _)

end Sweep.Current
