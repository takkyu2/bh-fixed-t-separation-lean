module

public import Sweep.LegLimit
public import Sweep.LegTrim

/-! # The joint law of the named starting positions and the closing permutation -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep

variable {L n : ℕ} {v g : ℝ}


namespace Kernel
open Mott.Marks

theorem location_sum (v : ℝ) (hg : 0 < g) (σ : Perm L) (x : Config L) :
    HasSum (fun n => ∑ w : Word L n, mass v g (σ,x,w))
      (Mott.labelledThermal L g⁻¹ (v*g) x (x ∘ σ) /
       ((L^3).factorial * Mott.Z L g⁻¹ (v*g))) := by
  have hh : HasSum (fun n => ∑ w : Word L n, Mott.raw g⁻¹ (v*g) (σ,x,w))
      (Real.exp (Mott.offset L (v*g)) * Mott.labelledThermal L g⁻¹ (v*g) x (x ∘ σ)) := by
    have h := Mott.matrix_series_entry (Mott.generator L g⁻¹ (v*g)) x (x ∘ σ)
    simp only [smul_eq_mul,Mott.word_entry,Mott.exp_generator,Matrix.smul_apply,
      mul_sum,mul_ite,mul_zero] at h
    exact h
  have h := (hh.mul_left (Real.exp (-(Mott.offset L (v*g))))).div_const
    (Nat.factorial (L ^ 3) * Mott.Z L g⁻¹ (v*g))
  rw [← mul_assoc (Real.exp _),← Real.exp_add,neg_add_cancel,Real.exp_zero,one_mul] at h
  simpa only [mass_eq v hg,Mott.mass,← sum_div,← mul_sum] using h

theorem bias_series (v : ℝ) (hg : 0 < g) (k : ℕ) (A : Site L → Site L → ℝ) :
    HasSum (block v g fun _ h => signedBias A k h.2.1 h.1) (observedBias v g k A) := by
  rw [observedBias,Mott.Profile.signedThermal,signedTrace,div_div]
  unfold block
  simp only [History,Fintype.sum_prod_type,sum_div]
  apply hasSum_sum
  intro σ _
  apply hasSum_sum
  intro x _
  simpa only [sum_mul,div_mul_eq_mul_div] using
    (location_sum v hg σ x).mul_right (signedBias A k x σ)

end Kernel
end Sweep
