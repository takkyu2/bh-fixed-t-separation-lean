module

public import Sweep.FlowTest

/-! # Nash inequality on the finite cubic torus at a variable real scale -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep.Current

open Bose ComplexConjugate
variable {L : ℕ} [NeZero L] {k l x y : Site L} {R : ℝ}


theorem count_low (L : ℕ) [NeZero L] (hr : 0 < R) (hl : R ≤ L) :
    ((low L R).card:ℝ) ≤ 8002 * ((L^3:ℕ):ℝ) / R^3 := by
  have h : ∑ _k ∈ low L R, R^2 ≤ 8002 * ((L^3:ℕ):ℝ) / R :=
    (sum_le_sum fun k hk => (in_low k R).mp hk).trans (low_mass L hr hl)
  rw [sum_const,nsmul_eq_mul,le_div_iff₀ hr, mul_assoc,← pow_succ] at h
  exact (le_div_iff₀ (by positivity)).mpr h

omit [NeZero L] in
theorem spectrum_bound (f : Site L → ℂ) (k : Site L) : ‖spectrum f k‖ ≤ ∑ x, ‖f x‖ := by
  refine (norm_sum_le _ (fun x => wave x k * f x)).trans_eq ?_
  simp only [norm_mul,norm_wave,one_mul]

theorem nash_scale (f : Site L → ℂ) (hr : 0 < R) (hl : R ≤ L) :
    ∑ x, ‖f x‖ ^ 2 ≤ 8002 / R^3 * (∑ x, ‖f x‖)^2 + R^2 * sobolev f := by
  let q := fun k => ‖spectrum f k‖ ^ 2
  have hd (k : Site L) :
      q k ≤ (if R^2 * delta k ≤ 1 then (∑ x, ‖f x‖)^2 else 0) + R^2 * (delta k * q k) := by
    split
    · refine le_add_of_le_of_nonneg (pow_le_pow_left₀ (norm_nonneg _) (spectrum_bound f k) 2)
        (mul_nonneg (sq_nonneg _) (mul_nonneg (mass_pos k).le (sq_nonneg _)))
    · rename_i h
      rw [zero_add,← mul_assoc]
      exact le_mul_of_one_le_left (sq_nonneg _) (le_of_not_ge h)
  have hv := NeZero.pos L
  have ht := sum_le_sum (s := univ) (fun k _ => hd k)
  rw [sum_add_distrib,← sum_filter,← mul_sum,sum_const,nsmul_eq_mul] at ht
  rw [parseval,sobolev_eq]
  refine (div_le_div_of_nonneg_right ht (by positivity)).trans ?_
  rw [add_div,mul_div_assoc (R^2)]
  refine add_le_add_left ?_ _
  exact (div_le_iff₀ (by positivity)).mpr
    ((mul_le_mul_of_nonneg_right (count_low L hr hl) (sq_nonneg _)).trans_eq (by ring))

theorem nash (f : Site L → ℂ) (hr : 0 < R) (hl : 2*R ≤ L) :
    ∑ x, ‖f x‖ ^ 2 ≤ 16004 / R^3 * (∑ x, ‖f x‖)^2 + 2*R^2 * lattice f := by
  have ht := nash_scale f hr (by linarith)
  rw [sobolev,mul_add,← mul_assoc,← mul_pow,mul_one_div] at ht
  have hu : R/(L:ℝ) ≤ 1/2 := by rw [div_le_iff₀ (side_pos _)]; linarith
  have hh := mul_le_mul_of_nonneg_right
    (show (R/(L:ℝ))^2 ≤ 1/4 by nlinarith [show 0 ≤ R/(L:ℝ) by positivity])
    (sum_nonneg (s := univ) (fun x _ => sq_nonneg ‖f x‖))
  rw [show 16004 / R^3 = 2 * (8002 / R^3) by ring]
  linarith only [ht,hh,sum_nonneg (s := univ) (fun x _ => sq_nonneg ‖f x‖)]

end Sweep.Current
