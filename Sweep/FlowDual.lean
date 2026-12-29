module

public import Sweep.FlowModulate

/-! # Dual energy of lattice currents including the constant part -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep.Current

open Bose ComplexConjugate
variable {L : ℕ} [NeZero L] {k l x y : Site L} {R : ℝ}


def lattice (f : Site L → ℂ) := ∑ i, ∑ x, ‖gradient f i x‖ ^ 2

def sobolev (f : Site L → ℂ) :=
  (1/(L:ℝ))^2 * ∑ x, ‖f x‖ ^ 2 + lattice f

theorem sobolev_eq (f : Site L → ℂ) :
    sobolev f = (∑ k, delta k * ‖spectrum f k‖ ^ 2) / ((L^3:ℕ):ℝ) := by
  rw [sobolev,parseval,lattice,gradient_energy,← mul_div_assoc,← add_div,mul_sum,← sum_add_distrib]
  simp only [delta,add_mul]

theorem norm_nonnegative (f : Site L → ℂ) : 0 ≤ neg f :=
  div_nonneg (sum_nonneg fun k _ => mul_nonneg (green_pos _).le (sq_nonneg _)) (by positivity)

theorem pair_symbol (a b : Site L → ℂ) :
    ‖∑ k, conj (a k) * b k‖ ^ 2 ≤
      (∑ k, green k * ‖a k‖ ^ 2) * ∑ k, delta k * ‖b k‖ ^ 2 := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le univ _) 2).trans ?_
  have hh (k : Site L) :
      ‖conj (a k) * b k‖ = (Real.sqrt (green k) * ‖a k‖) * (Real.sqrt (delta k) * ‖b k‖) := by
    rw [norm_mul,Complex.norm_conj,green,Real.sqrt_inv]
    have := Real.sqrt_pos.mpr (mass_pos k)
    field_simp
  simp_rw [hh]
  refine (sum_mul_sq_le_sq_mul_sq _ _ _).trans_eq ?_
  simp only [mul_pow,Real.sq_sqrt (green_pos _).le,Real.sq_sqrt (mass_pos _).le]

theorem paired (f g : Site L → ℂ) :
    ‖∑ x, conj (f x) * g x‖ ^ 2 ≤ neg f * sobolev g := by
  have h := duality f (spectrum g)
  rw [invert] at h
  rw [h,sobolev_eq,neg,norm_div,Complex.norm_natCast,div_pow,div_mul_div_comm,← sq]
  exact div_le_div_of_nonneg_right (pair_symbol _ _) (sq_nonneg _)

theorem weighted_pair (f g : Site L → ℂ) :
    ‖∑ x, f x * g x‖ ^ 2 ≤ neg f * sobolev g := by
  have h := paired f (fun x => conj (g x))
  rw [show sobolev (fun x => conj (g x)) = sobolev g by
    simp only [sobolev,lattice,gradient,← map_sub,Complex.norm_conj]] at h
  simpa only [← map_mul,← map_sum,Complex.norm_conj] using h

end Sweep.Current
