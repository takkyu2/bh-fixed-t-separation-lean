module

public import Sweep.Bridge

/-! # A single charge threshold for the full half-line -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep

variable {L n : ℕ} {v g : ℝ}

/-- The auxiliary width in repulsion units lies in [512,1024]. -/
def G : ℝ := (Mott.rateRadius 1024)⁻¹

theorem G_one : 1 ≤ G := by
  rw [G, one_le_inv₀ (Mott.rateRadius_pos _)]
  have h := Real.exp_le_one_iff.mpr (show -((1024:ℝ)/8) - 3 ≤ 0 by norm_num)
  unfold Mott.rateRadius
  linarith

theorem G_pos : 0 < G := zero_lt_one.trans_le G_one

theorem charge_at (hv : 512 ≤ v) (hg : G ≤ g) : Mott.ChargeAt g⁻¹ (v*g) := by
  have h1 := G_one.trans hg
  have ht : 512 ≤ v*g := hv.trans (le_mul_of_one_le_right (by linarith) h1)
  obtain ⟨m,w,hw,hw',he⟩ := Mott.choose_layers (by norm_num) ht
  have h : 0 < g := G_pos.trans_le hg
  have hr := inv_anti₀ G_pos hg
  rw [G, inv_inv] at hr
  rw [he]
  apply Mott.charge_layers m (inv_pos.mpr h).le (hr.trans ?_) hw
  unfold Mott.rateRadius
  exact div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) (by norm_num)

theorem charge_bound (hv : 512 ≤ v) (hg : G ≤ g) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ L : ℕ, 3 ≤ L → ∀ i : Axis,
      0 ≤ Y v g i L ∧ Y v g i L ≤ C * Real.exp (-c * L) := by
  obtain ⟨D,c,hD,hc,h⟩ := charge_at hv hg
  have hp := G_pos.trans_le hg
  refine ⟨g*D,c, mul_pos hp hD,hc,fun L hl i => ?_⟩
  obtain ⟨h₁,h₂,_⟩ := (h L hl).2.2 i
  rw [Y_eq v hp, mul_assoc]
  exact ⟨mul_nonneg hp.le h₁, mul_le_mul_of_nonneg_left h₂ hp.le⟩

theorem charge_limit (hv : 512 ≤ v) (hg : G ≤ g) (i : Axis) :
    Tendsto (Y v g i) atTop (𝓝 0) := by
  obtain ⟨C,c,_,hc,h⟩ := charge_bound hv hg
  have he : Tendsto (fun L : ℕ => c * (L:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hc
  have h' : Tendsto (fun L : ℕ => C * Real.exp (-c * L)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, neg_mul, mul_zero] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp he).const_mul C
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h'
    ((eventually_ge_atTop 3).mono fun L hl => (h L hl i).1)
    ((eventually_ge_atTop 3).mono fun L hl => (h L hl i).2)

theorem charge_vanish (hv : 512 ≤ v) (hg : G ≤ g) (i : Axis) :
    Yplus v g i = 0 := (charge_limit hv hg i).limsup_eq

end Sweep
