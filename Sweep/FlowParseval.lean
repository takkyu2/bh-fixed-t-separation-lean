module

public import Sweep.FlowCharacter

/-! # Parseval identities in inverse-volume normalization -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep.Current

open Bose ComplexConjugate
variable {L : ℕ} [NeZero L] {k l x y : Site L} {R : ℝ}


theorem volume_ne (L : ℕ) [NeZero L] : ((L^3:ℕ):ℂ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (pow_ne_zero _ (NeZero.ne L))

theorem invert (f : Site L → ℂ) : synthesize (spectrum f) = f := by
  funext x
  simp only [synthesize,spectrum,mul_sum]
  rw [sum_comm]
  simp only [← mul_assoc,← sum_mul,switch_wave x]
  have h (y : Site L) : ∑ k, conj (wave k x) * wave y k =
      if x = y then ((L^3:ℕ):ℂ) else 0 := by
    simp only [switch_wave y,wave_orthogonal]
  simp [h,ite_mul]
  exact mul_div_cancel_left₀ _ (pow_ne_zero 3 (Nat.cast_ne_zero.mpr (NeZero.ne L)))

theorem reconstruct (f : Site L → ℂ) : spectrum (synthesize f) = f := by
  funext k
  simp only [spectrum,synthesize,← mul_div_assoc,← sum_div,mul_sum,← mul_assoc]
  rw [sum_comm]
  simp only [← sum_mul,mul_comm (wave _ k),wave_orthogonal]
  simp [ite_mul]
  exact mul_div_cancel_left₀ _ (pow_ne_zero 3 (Nat.cast_ne_zero.mpr (NeZero.ne L)))

omit [NeZero L] in
theorem duality (f a : Site L → ℂ) :
    ∑ x, conj (f x) * synthesize a x =
      (∑ k, conj (spectrum f k) * a k) / ((L^3:ℕ):ℂ) := by
  simp only [synthesize,spectrum,← mul_div_assoc,← sum_div,mul_sum,map_sum,map_mul,sum_mul]
  rw [sum_comm]
  exact congrArg (· / _) (sum_congr rfl fun k _ => sum_congr rfl fun x _ => by ring)

theorem parseval (f : Site L → ℂ) :
    ∑ x, ‖f x‖ ^ 2 = (∑ k, ‖spectrum f k‖ ^ 2) / ((L^3:ℕ):ℝ) := by
  have h := duality f (spectrum f)
  rw [invert] at h
  apply Complex.ofReal_injective
  simpa only [Complex.ofReal_div,Complex.ofReal_sum,Complex.ofReal_natCast,Complex.sq_norm,
    Complex.normSq_eq_conj_mul_self] using h

theorem norm_inverse (f : Site L → ℂ) :
    ∑ x, ‖synthesize f x‖ ^ 2 = (∑ k, ‖f k‖ ^ 2) / ((L^3:ℕ):ℝ) := by
  rw [parseval,reconstruct]

end Sweep.Current
