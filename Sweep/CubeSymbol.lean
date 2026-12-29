module

public import Sweep.CubeWave

/-! # Fourier multiplier of the spatial average with a positive lower bound -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Spatial
set_option synthInstance.maxSize 512

open Sweep.Current Sweep.Bose ComplexConjugate
variable {L a : ℕ} [NeZero L] {x y k : Site L} {R : ℝ}

theorem translate_mode (f : Site L → ℂ) (x k : Site L) :
    Sweep.Current.spectrum (fun y => f (y+x)) k =
      conj (wave x k) * Sweep.Current.spectrum f k := by
  rw [Sweep.Current.spectrum,Sweep.Current.spectrum,mul_sum]
  conv_rhs => rw [← Equiv.sum_comp (Equiv.addRight x)]
  refine sum_congr rfl fun y _ => ?_
  rw [Equiv.coe_addRight,switch_wave (y+x),wave_add,switch_wave k y,switch_wave k x,
    wave_bar,mul_comm (wave y k) (wave x k),mul_assoc (wave x k),
    inv_mul_cancel_left₀ (show wave x k ≠ 0 from norm_ne_zero_iff.mp (by rw [norm_wave]; norm_num))]

def boxSymbol (a : ℕ) (k : Site L) :=
  (∑ u : Site a, conj (wave (offset L u) k)) / ((a^3:ℕ):ℂ)

theorem smooth_symbol (a : ℕ) (f : Site L → ℝ) (k : Site L) :
    Sweep.Current.spectrum (fun x => ↑(smooth a f x)) k =
      boxSymbol a k * Sweep.Current.spectrum (fun x => ↑(f x)) k := by
  unfold boxSymbol
  rw [div_mul_eq_mul_div,sum_mul]
  simp_rw [← translate_mode]
  simp only [Sweep.Current.spectrum,smooth,unif_eval,site_card,Complex.ofReal_div,
    Complex.ofReal_sum,Complex.ofReal_natCast,← mul_div_assoc,← sum_div,mul_sum]
  rw [sum_comm]

theorem boxSymbol_lower (h : 0 < a) (ha : a ≤ L) (hR : 6 * (a:ℝ) ≤ R)
    (hk : k ∈ low L R) : 1/2 ≤ ‖boxSymbol a k‖ := by
  have hp : (0:ℝ) < ((a^3:ℕ):ℝ) := by positivity
  rw [boxSymbol,norm_div,Complex.norm_natCast,le_div_iff₀ hp]
  refine le_trans ?_ (Complex.re_le_norm _)
  simp only [Complex.re_sum,Complex.conj_re]
  refine le_trans ?_ (sum_le_sum fun u _ => wave_offset ha hR hk u)
  rw [sum_const,card_univ,site_card,nsmul_eq_mul,mul_comm]

theorem smooth_lower (h : 0 < a) (ha : a ≤ L) (hR : 6 * (a:ℝ) ≤ R)
    (hk : k ∈ low L R) (f : Site L → ℝ) :
    ‖Sweep.Current.spectrum (fun x => ↑(f x)) k‖^2 ≤
      4 * ‖Sweep.Current.spectrum (fun x => ↑(smooth a f x)) k‖^2 := by
  rw [smooth_symbol,norm_mul,mul_pow]
  have hs := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) (boxSymbol_lower h ha hR hk) 2
  linarith only [mul_le_mul_of_nonneg_right hs
    (sq_nonneg ‖Sweep.Current.spectrum (fun x => ↑(f x)) k‖)]

end Mott.Spatial
