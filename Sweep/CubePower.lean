module

public import Sweep.CubeSymbol

/-! # Spatial domination of all nonconstant low Fourier modes after centering -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Spatial
set_option synthInstance.maxSize 512

open Sweep.Current Sweep.Bose ComplexConjugate
variable {L a : ℕ} [NeZero L] {x y k : Site L} {R : ℝ}

def fourier (f : Site L → ℝ) (k : Site L) :=
  Sweep.Current.spectrum (fun x => ↑(f x)) k

def bandPower (R : ℝ) (f : Site L → ℝ) :=
  (∑ k ∈ (low L R).erase 0, ‖fourier f k‖^2) / ((L^3:ℕ):ℝ)

theorem band_nonnegative (R : ℝ) (f : Site L → ℝ) : 0 ≤ bandPower R f := by
  unfold bandPower; positivity

theorem band_parseval (R : ℝ) (f : Site L → ℝ) :
    bandPower R f ≤ ∑ x, f x ^ 2 := by
  have he := parseval (L := L) (fun x => (f x : ℂ))
  simp only [Complex.norm_real,Real.norm_eq_abs,sq_abs] at he
  rw [he]
  exact div_le_div_of_nonneg_right (sum_le_sum_of_subset_of_nonneg (subset_univ _)
    (fun _ _ _ => sq_nonneg _)) (by positivity)

theorem fourier_const (hk : k ≠ 0) (c : ℝ) :
    fourier (fun _ => c) k = 0 := by
  have he := wave_orthogonal 0 k
  simp only [wave_zero,map_one,one_mul,ite_eq_right (Ne.symm hk)] at he
  rw [fourier,Sweep.Current.spectrum,← sum_mul,he,zero_mul]

omit [NeZero L] in
theorem fourier_sub (f g : Site L → ℝ) (k : Site L) :
    fourier (f-g) k = fourier f k - fourier g k := by
  simp only [fourier,Sweep.Current.spectrum,Pi.sub_apply,Complex.ofReal_sub,mul_sub,sum_sub_distrib]

theorem band_center (R : ℝ) (f : Site L → ℝ) (c : ℝ) :
    bandPower R (fun x => f x - c) = bandPower R f := by
  unfold bandPower
  refine congrArg (· / ((L^3:ℕ):ℝ)) (sum_congr rfl fun k hk => ?_)
  have hs : fourier (fun x => f x - c) k = fourier f k - fourier (fun _ => c) k :=
    fourier_sub f (fun _ => c) k
  rw [hs,fourier_const (mem_erase.mp hk).1,sub_zero]

theorem band_smooth (h : 0 < a) (ha : a ≤ L) (hR : 6 * (a:ℝ) ≤ R)
    (f : Site L → ℝ) :
    bandPower R f ≤ 4 * ∑ x, smooth a f x ^ 2 := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (band_parseval R (smooth a f)) (by norm_num))
  rw [bandPower,bandPower,← mul_div_assoc,mul_sum]
  exact div_le_div_of_nonneg_right (sum_le_sum fun k hk =>
    smooth_lower h ha hR (mem_erase.mp hk).2 f) (by positivity)

theorem band_difference (R : ℝ) (f g : Site L → ℝ) :
    bandPower R f ≤ 2 * bandPower R g + 2 * ∑ x, (f x - g x)^2 := by
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (band_parseval R (f-g)) zero_le_two))
  simp only [bandPower,← mul_div_assoc,← add_div,mul_sum,← sum_add_distrib]
  refine div_le_div_of_nonneg_right (sum_le_sum fun k _ => ?_) (by positivity)
  rw [fourier_sub]
  have hh : ‖fourier f k‖ ≤ ‖fourier g k‖ + ‖fourier f k - fourier g k‖ := by
    simpa only [add_sub_cancel] using norm_add_le (fourier g k) (fourier f k - fourier g k)
  linarith only [pow_le_pow_left₀ (norm_nonneg _) hh 2,
    sq_nonneg (‖fourier g k‖ - ‖fourier f k - fourier g k‖)]

end Mott.Spatial
