module

public import Sweep.FlowNash

/-! # Poincaré inequality and resistance between two arbitrary lattice points -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep.Current

open Bose ComplexConjugate
variable {L : ℕ} [NeZero L] {k l x y : Site L} {R : ℝ}


theorem mean_zero (f : Site L → ℂ) :
    ∑ x, (f x - mean f) = 0 := by
  rw [sum_sub_distrib,sum_const,card_univ,Mott.site_card,nsmul_eq_mul,mean,
    mul_div_cancel₀ _ (volume_ne L),sub_self]

omit [NeZero L] in
theorem lattice_center (f : Site L → ℂ) (c : ℂ) :
    lattice (fun x => f x - c) = lattice f := by
  simp only [lattice,gradient,sub_sub_sub_cancel_right]

theorem poincare_zero {f : Site L → ℂ} (h : ∑ x, f x = 0) :
    (1/(L:ℝ))^2 * ∑ x, ‖f x‖ ^ 2 ≤ lattice f := by
  rw [parseval,lattice,gradient_energy,← mul_div_assoc,mul_sum]
  refine div_le_div_of_nonneg_right (sum_le_sum fun k _ => ?_) (by positivity)
  by_cases hk : k = 0
  · subst k; simp [spectrum,wave_zero,h]
  exact mul_le_mul_of_nonneg_right (gap_lower hk) (sq_nonneg _)

theorem poincare (f : Site L → ℂ) :
    ∑ x, ‖f x - mean f‖ ^ 2 ≤ (L:ℝ)^2 * lattice f := by
  have h := poincare_zero (mean_zero f)
  rw [lattice_center,one_div,inv_pow,inv_mul_le_iff₀ (pow_pos (side_pos L) 2)] at h
  exact h

theorem point_center (f : Site L → ℂ) (x : Site L) :
    ‖f x - mean f‖ ^ 2 ≤ 16006 * lattice f := by
  have h := point_eval (fun z => f z - mean f) x
  rw [sobolev,lattice_center] at h
  have h' := poincare_zero (mean_zero f)
  rw [lattice_center] at h'
  linarith only [h,h']

theorem resistance (f : Site L → ℂ) (x y : Site L) :
    ‖f x - f y‖ ^ 2 ≤ 64024 * lattice f := by
  have h : ‖f x - f y‖ ≤ ‖f x - mean f‖ + ‖f y - mean f‖ := by
    rw [← sub_sub_sub_cancel_right (f x) (f y) (mean f)]
    exact norm_sub_le _ _
  have hh := pow_le_pow_left₀ (norm_nonneg _) h 2
  linarith only [hh,point_center f x,point_center f y,
    sq_nonneg (‖f x - mean f‖ - ‖f y - mean f‖)]

end Sweep.Current
