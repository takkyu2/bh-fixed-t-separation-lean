module

public import Sweep.FlowPoincare

/-! # Real lattice estimates for comparison with a retained chain -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep.Current

open Bose ComplexConjugate
variable {L : ℕ} [NeZero L] {k l x y : Site L} {R : ℝ}


def grid (f : Site L → ℝ) := ∑ i, ∑ x, (f (ahead x i) - f x)^2

omit [NeZero L] in
theorem grid_eq (f : Site L → ℝ) :
    lattice (fun x => (f x:ℂ)) = grid f := by
  simp only [lattice,gradient,grid,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,sq_abs]

omit [NeZero L] in
theorem grid_pos (f : Site L → ℝ) : 0 ≤ grid f :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

theorem nash_real (f : Site L → ℝ) (hr : 0 < R) (hl : 2*R ≤ L) :
    ∑ x, (f x)^2 ≤ 16004 / R^3 * (∑ x, |f x|)^2 + 2*R^2 * grid f := by
  simpa only [grid_eq,Complex.norm_real,Real.norm_eq_abs,sq_abs] using
    nash (fun x => (f x:ℂ)) hr hl

theorem poincare_real (f : Site L → ℝ) :
    ∑ x, (f x - (∑ y, f y) / ((L^3:ℕ):ℝ))^2 ≤ (L:ℝ)^2 * grid f := by
  simpa only [grid_eq,mean,← Complex.ofReal_natCast,← Complex.ofReal_sum,← Complex.ofReal_div,
    ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,sq_abs] using
      poincare (fun x => (f x:ℂ))

theorem resistance_real (f : Site L → ℝ) (x y : Site L) :
    (f x - f y)^2 ≤ 64024 * grid f := by
  simpa only [grid_eq,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,sq_abs]
    using resistance (fun x => (f x:ℂ)) x y

theorem mean_pair (f : Site L → ℂ) (u : Site L → ℝ) (h : ∑ x, u x = 0) :
    ‖∑ x, f x * u x‖ ^ 2 ≤ 2 * neg f * grid u := by
  have hh : ∑ x, (u x:ℂ) = 0 := by rw [← Complex.ofReal_sum,h,Complex.ofReal_zero]
  have hp := poincare_zero hh
  have hu := weighted_pair f (fun x => (u x:ℂ))
  rw [sobolev] at hu
  rw [← grid_eq]
  exact hu.trans ((mul_le_mul_of_nonneg_left (add_le_add_left hp _) (norm_nonnegative f)).trans_eq
    (by ring))

end Sweep.Current
