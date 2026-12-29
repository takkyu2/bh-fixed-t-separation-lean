module

public import Sweep.CubePower

/-! # The inverse Laplacian on currents written as finite differences of local fields -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Spatial
set_option synthInstance.maxSize 512

open Sweep.Current Sweep.Bose ComplexConjugate
variable {L a : ℕ} [NeZero L] {x y k : Site L} {R : ℝ}

def lowPrice (R : ℝ) (F : Site L → ℂ) :=
  (∑ k ∈ low L R, Sweep.Current.green k * ‖F k‖^2) / ((L^3:ℕ):ℝ)

def diffWave (x : Site L) (f : Site L → ℝ) (k : Site L) :=
  (wave x k - 1) * fourier f k

theorem lowPrice_nonneg (R : ℝ) (F : Site L → ℂ) : 0 ≤ lowPrice R F :=
  div_nonneg (sum_nonneg fun _ _ => mul_nonneg (green_pos _).le (sq_nonneg _))
    (Nat.cast_nonneg _)

theorem wave_gain (x k : Site L) :
    Sweep.Current.green k * ‖wave x k - 1‖^2 ≤ (separation 0 x:ℝ)^2 := by
  have h₁ := wave_distance k 0 x
  rw [switch_wave 0,wave_zero,norm_sub_rev] at h₁
  have h₂ := pow_le_pow_left₀ (norm_nonneg _) h₁ 2
  rw [mul_pow,Real.sq_sqrt (gap_nn _)] at h₂
  rw [Sweep.Current.green,inv_mul_le_iff₀ (mass_pos _),delta]
  linarith only [h₂,mul_nonneg (sq_nonneg ((separation 0 x):ℝ))
    (sq_nonneg (1/(L:ℝ)))]

theorem diff_low (R : ℝ) (x : Site L) (f : Site L → ℝ) :
    lowPrice R (diffWave x f) ≤ (separation 0 x:ℝ)^2 * bandPower R f := by
  let G := fun k => Sweep.Current.green k * ‖diffWave x f k‖^2
  have he : ∑ k ∈ (low L R).erase 0, G k = ∑ k ∈ low L R, G k := by
    by_cases h : (0 : Site L) ∈ low L R
    · simpa only [G,diffWave,wave_zero,sub_self,zero_mul,norm_zero,
        sq, mul_zero,add_zero] using sum_erase_add (low L R) G h
    rw [erase_eq_of_notMem h]
  unfold lowPrice bandPower
  rw [← mul_div_assoc,mul_sum,← he]
  refine div_le_div_of_nonneg_right (sum_le_sum fun k _ => ?_) (Nat.cast_nonneg _)
  unfold G diffWave
  rw [norm_mul,mul_pow,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (wave_gain x k) (sq_nonneg _)

theorem low_add (R : ℝ) (F G : Site L → ℂ) :
    lowPrice R (F + G) ≤ 2*lowPrice R F + 2*lowPrice R G := by
  simp only [lowPrice,← mul_div_assoc,← add_div,mul_sum,← sum_add_distrib,Pi.add_apply]
  refine div_le_div_of_nonneg_right (sum_le_sum fun k _ => ?_) (Nat.cast_nonneg _)
  exact (mul_le_mul_of_nonneg_left (Sweep.Chain.norm_add_two _ _) (green_pos _).le).trans_eq
    (by ring)

end Mott.Spatial
