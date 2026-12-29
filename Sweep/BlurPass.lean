module

public import Sweep.BlurGain

/-! # Triple averaging and the exact finite-frequency cutoff -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Spatial
set_option synthInstance.maxSize 512


open Sweep.Current Sweep.Bose ComplexConjugate
variable {L a : ℕ} [NeZero L] [NeZero a] {x y k : Site L} {R : ℝ}


def blur (a : ℕ) (f : Site L → ℝ) := smooth a (smooth a (smooth a f))

omit [NeZero a] in
theorem blur_mode (f : Site L → ℝ) (k : Site L) :
    ‖fourier (blur a f) k‖^2 = ‖boxSymbol a k‖^6 * ‖fourier f k‖^2 := by
  simp only [blur,fourier,smooth_symbol,norm_mul,mul_pow]
  ring

theorem blur_bottom (ha : a ≤ L) (f : Site L → ℝ) (k : Site L) :
    (a:ℝ)^2 * ‖fourier (blur a f) k‖^2 ≤ 13 * (green k * ‖fourier f k‖^2) := by
  rw [blur_mode,← mul_assoc,← mul_assoc]
  refine mul_le_mul_of_nonneg_right (le_trans ?_ (symbol_green ha k)) (sq_nonneg _)
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (norm_nonneg _) (box_abs _ _) (by decide)) (sq_nonneg _)

theorem blur_top (ha : a ≤ L) (hR : R^2 ≤ a) (f : Site L → ℝ) (hk : k ∈ (low L R)ᶜ) :
    (a:ℝ)^2 * ‖fourier (blur a f) k‖^2 ≤ 2197/a * ‖fourier f k‖^2 := by
  rw [blur_mode,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (symbol_high ha hR hk) (sq_nonneg _)

theorem power_identity (f : Site L → ℝ) :
    ∑ x, f x ^ 2 = (∑ k, ‖fourier f k‖^2) / ((L^3:ℕ):ℝ) := by
  simpa only [fourier,Complex.norm_real,Real.norm_eq_abs,sq_abs] using
    parseval (fun x => (f x : ℂ))

theorem blur_power (ha : a ≤ L) (hR : R^2 ≤ a) (f : Site L → ℝ) :
    (a:ℝ)^2 * (∑ x, (blur a f x)^2) ≤
      13 * lowPrice R (fourier f) + 2197/a * ∑ x, (f x)^2 := by
  rw [power_identity,power_identity f,lowPrice,← mul_div_assoc,← mul_div_assoc,← mul_div_assoc,
    ← add_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [← sum_add_sum_compl (low L R),mul_add,mul_sum,mul_sum,mul_sum]
  refine add_le_add (sum_le_sum (fun _ _ => blur_bottom ha f _)) ?_
  rw [mul_sum]
  exact (sum_le_sum fun _ hk => blur_top ha hR f hk).trans
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => by positivity)

end Mott.Spatial
