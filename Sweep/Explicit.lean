module

public import Mott.ChargeDecay
public import Mathlib

/-! # An explicit absolute charge cutoff -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep

variable {L n : ℕ} {v g : ℝ}


theorem fixed_layers {β : ℝ} (h : 4608 ≤ β) :
    ∃ m : ℕ, ∃ w : ℝ, 512 ≤ w ∧ w ≤ 576 ∧ β = ((m+1:ℕ):ℝ)*w := by
  have h₁ : (9:ℕ) ≤ ⌊β/512⌋₊ := Nat.le_floor (by norm_num; linarith)
  obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero (show ⌊β/512⌋₊ ≠ 0 by omega)
  have hf := Nat.floor_le (show 0 ≤ β/512 by linarith)
  have hg := Nat.lt_floor_add_one (β/512)
  rw [hm] at hf hg h₁
  have h₂ : (9:ℝ) ≤ ((m+1:ℕ):ℝ) := by exact_mod_cast h₁
  refine ⟨m,β/((m+1:ℕ):ℝ),?_,?_,(mul_div_cancel₀ _ (by positivity)).symm⟩
  · rw [le_div_iff₀ (by positivity)]
    linarith
  rw [div_le_iff₀ (by positivity)]
  linarith

theorem clipped_radius : ((10:ℝ)^19)⁻¹ ≤ Mott.rateRadius 264 := by
  have he : Real.exp 1 ≤ 68/25 := by linarith only [Real.exp_one_lt_d9]
  have hu := pow_le_pow_left₀ (Real.exp_pos _).le he 36
  rw [← Real.exp_nat_mul] at hu
  norm_num at hu
  rw [Mott.rateRadius,show -((264:ℝ)/8)-3 = -36 by norm_num,Real.exp_neg,
    inv_eq_one_div,inv_eq_one_div]
  field_simp
  linarith

theorem charge_explicit (hv : 1 ≤ v) (hg : 10^19 ≤ g) :
    Mott.ChargeAt g⁻¹ (v*g) := by
  have hp : 0 < g := by linarith
  have ht : 4608 ≤ v*g := le_trans (by linarith : 4608 ≤ g) (le_mul_of_one_le_left hp.le hv)
  obtain ⟨m,w,hw,hu,he⟩ := fixed_layers ht
  rw [he]
  exact Mott.charge_layers_of_rate m (inv_pos.mpr hp).le
    (Or.inr ⟨hu,(inv_anti₀ (by positivity) hg).trans clipped_radius⟩) hw

end Sweep
