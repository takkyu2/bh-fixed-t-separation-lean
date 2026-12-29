module

public import Sweep.CubeGreen

/-! # Physical difference fields and their Fourier representation -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Spatial
set_option synthInstance.maxSize 512

open Sweep.Current Sweep.Bose ComplexConjugate
variable {L a : ℕ} [NeZero L] {x y k : Site L} {R : ℝ}
open Tags
variable {n : ℕ} {F : Site L → Site L → ℝ} {A : (Site L → ℝ) → ℝ}

def tests (n : ℕ) (F : Site L → Site L → ℝ) (f : Site L → ℝ) :=
  ∑ o ∈ ball 0 n, ∑ x, F o x * (f (x+o) - f x)

def amplitude (A : (Site L → ℝ) → ℝ) (k : Site L) : ℂ :=
  ⟨A (fun x => (wave x k).re),A (fun x => (wave x k).im)⟩

omit [NeZero L] in
theorem amplitude_sub (A B : (Site L → ℝ) → ℝ) :
    amplitude (fun f => A f - B f) = amplitude A - amplitude B := by
  funext k
  rfl

theorem diff_sum (o : Site L) (g : Site L → ℝ) (k : Site L) :
    diffWave o g k = ∑ x, (g x:ℂ) * (wave (x+o) k - wave x k) := by
  rw [diffWave,fourier,Sweep.Current.spectrum,mul_sum]
  exact sum_congr rfl fun x _ => by
    rw [switch_wave (x+o),wave_add,switch_wave k x,switch_wave k o]
    ring

theorem amplitude_tests (n : ℕ) (F : Site L → Site L → ℝ) (k : Site L) :
    amplitude (tests n F) k = ∑ o ∈ ball 0 n, diffWave o (F o) k := by
  simp_rw [diff_sum]
  apply Complex.ext <;> simp [tests,amplitude,Complex.re_sum,Complex.im_sum]

theorem finite_price {ι : Type} (R : ℝ) (T : Finset ι) (G : ι → Site L → ℂ) :
    lowPrice R (fun k => ∑ i ∈ T, G i k) ≤
      #T * ∑ i ∈ T, lowPrice R (G i) := by
  have he (k : Site L) :
      ‖∑ i ∈ T, G i k‖^2 ≤ #T * ∑ i ∈ T, ‖G i k‖^2 := by
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) _).trans ?_
    simpa only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] using
      sum_mul_sq_le_sq_mul_sq T (fun _ => (1:ℝ)) (fun i => ‖G i k‖)
  simp only [lowPrice,← sum_div,← mul_div_assoc]
  conv_rhs => rw [sum_comm,mul_sum]
  refine div_le_div_of_nonneg_right (sum_le_sum fun k _ => ?_) (by positivity)
  rw [← mul_sum,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (he k) (green_pos _).le

end Mott.Spatial
