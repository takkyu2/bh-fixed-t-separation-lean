module

public import Sweep.GreenSum

/-! # Subadditivity up to a factor two for the massive Fourier symbol -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep.Current

open Bose
variable {L n : ℕ} [NeZero L] {R v g : ℝ} {k l : Site L}


theorem phase_add (k l : Fin L) : cis (angle (k+l)) = cis (angle k) * cis (angle l) := by
  rw [← cis_sum]
  by_cases h : L ≤ k.val + l.val
  · have hp := side_pos L
    have hu : angle k + angle l = angle (k+l) + 2*Real.pi := by
      simp only [angle,Fin.val_add_eq_ite,ite_eq_left h,Nat.cast_sub h,Nat.cast_add]
      field_simp
      ring
    have ht : cis (2*Real.pi) = 1 := by
      simpa only [cis,Complex.ofReal_mul,Complex.ofReal_ofNat] using Complex.exp_two_pi_mul_I
    rw [hu,cis_sum,ht,mul_one]
  simp only [angle,Fin.val_add_eq_ite,ite_eq_right h,Nat.cast_add]
  congr 1
  ring

theorem phase_norm (x : ℝ) : ‖cis x‖ = 1 := Complex.norm_exp_ofReal_mul_I x

theorem phase_gap (x : ℝ) : ‖cis x - 1‖ ^ 2 = 2 * (1-Real.cos x) := by
  rw [Complex.sq_norm,Complex.normSq_sub,Complex.normSq_eq_norm_sq,phase_norm]
  simp only [map_one,mul_one,cis,Complex.exp_ofReal_mul_I_re]
  ring

theorem phase_triangle (k l : Fin L) :
    ‖cis (angle (k+l)) - 1‖ ≤ ‖cis (angle k) - 1‖ + ‖cis (angle l) - 1‖ := by
  rw [phase_add,show cis (angle k) * cis (angle l) - 1 =
    (cis (angle k) - 1) * cis (angle l) + (cis (angle l) - 1) by ring]
  exact (norm_add_le _ _).trans_eq (by rw [norm_mul,phase_norm,mul_one])

theorem gap_add (k l : Site L) : gap (k+l) ≤ 2 * (gap k + gap l) := by
  simp only [gap,Pi.add_apply,← phase_gap,← sum_add_distrib,mul_sum]
  refine sum_le_sum fun i _ => ?_
  have h := pow_le_pow_left₀ (norm_nonneg _) (phase_triangle (k i) (l i)) 2
  linarith only [h,sq_nonneg (‖cis (angle (k i)) - 1‖ - ‖cis (angle (l i)) - 1‖)]

theorem delta_add (k l : Site L) : delta (k+l) ≤ 2 * (delta k + delta l) := by
  unfold delta
  linarith only [gap_add k l,sq_nonneg (1/(L:ℝ))]

theorem product_green (k l : Site L) :
    green k * green l ≤ 2 * green (k+l) * (green k + green l) := by
  have h₁ := mass_pos k
  have h₂ := mass_pos l
  have h₃ := mass_pos (k+l)
  unfold green
  field_simp
  linarith only [delta_add k l]

end Sweep.Current
