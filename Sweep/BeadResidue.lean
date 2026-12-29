module

public import Sweep.BeadAmount

/-! # Removing the mass deviation with two moving physical length thresholds -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Sweep.Grains
set_option synthInstance.maxSize 512

variable {L n : ℕ} {v g t : ℝ}
open Mott.Wind Mott.Wind.Resolvent


open Mott.Profile.Setup

theorem short_ratio :
    Tendsto (fun L : ℕ => ((L^2:ℕ):ℝ)/(L^3:ℕ)) atTop (𝓝 0) := by
  have h : Tendsto (fun L : ℕ => (L:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_natCast_atTop_atTop.inv_tendsto_atTop
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with L hl
  push_cast
  field_simp

theorem long_cut :
    Tendsto (fun L : ℕ => L^3 / Nat.log 2 L) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ (tendsto_pow_atTop (by decide : 2 ≠ 0))
  filter_upwards [logarithm.eventually (eventually_gt_atTop 0)] with L hl
  apply (Nat.le_div_iff_mul_le hl).mpr
  rw [pow_succ L 2]
  exact Nat.mul_le_mul_left _ (Nat.log_le_self _ _)

theorem long_ratio :
    Tendsto (fun L : ℕ => ((L^3 / Nat.log 2 L:ℕ):ℝ)/(L^3:ℕ)) atTop (𝓝 0) := by
  have h : Tendsto (fun L : ℕ => (Nat.log 2 L:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp logarithm
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h.inv_tendsto_atTop
    (Eventually.of_forall fun _ => by positivity) ?_
  filter_upwards [logarithm.eventually (eventually_gt_atTop 0),eventually_gt_atTop 0] with L hl hL
  change _ ≤ (Nat.log 2 L:ℝ)⁻¹
  rw [div_le_iff₀ (by positivity),le_inv_mul_iff₀ (by positivity),mul_comm]
  exact_mod_cast Nat.div_mul_le_self (L^3) (Nat.log 2 L)

theorem residue_wedge :
    ∃ σ G : ℝ, 2048 ≤ σ ∧ 10^19 ≤ G ∧
      ∀ v > (0:ℝ), ∀ g ≥ G, σ ≤ 2*v/g →
        31/32 ≤ θminus v g ∧ θminus v g < 1 ∧
        Tendsto (residue v g (θminus v g)) atTop (𝓝 0) := by
  obtain ⟨s,G,hs,hG,h⟩ := full_lengths
  refine ⟨s,G,hs,hG,?_⟩
  intro v hv g hg ht
  obtain ⟨h₀,h₁,h₂,_,_,hr,_⟩ := h v hv g hg ht
  refine ⟨h₀,h₁.trans_lt h₂,?_⟩
  have ha := (hr _ (tendsto_pow_atTop (by decide)) short_ratio).2 1 one_pos
  have hb := (hr _ long_cut long_ratio).2 1 one_pos
  simp only [Real.rpow_one] at ha hb
  have hc := (ha.const_mul 2).add hb
  rw [mul_zero,add_zero] at hc
  exact hc

end Sweep.Grains
