module

public import Sweep.ScaleOrder
public import Sweep.CommonWinding

/-! # The individual and ordered cross winding terms have exact growth exponent one -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep

variable {L n : ℕ} {v g : ℝ}


theorem exponent_one :
    ∃ σ G c : ℝ, 2048 ≤ σ ∧ 10^19 ≤ G ∧ 0 < c ∧
      ∀ v > (0:ℝ), ∀ g ≥ G, σ ≤ 2*v/g → ∃ a : ℕ,
        (∀ᶠ L : ℕ in atTop, ∀ i, c*(2*v/g) ≤ -J v g i L / L ∧
          -J v g i L / L ≤ I v g i L / L ∧ I v g i L / L ≤ (Nat.log 2 L:ℝ)^a) ∧
        ∀ i : Axis,
          Tendsto (fun L : ℕ => Real.log (I v g i L) / Real.log L) atTop (𝓝 1) ∧
          Tendsto (fun L : ℕ => Real.log (-J v g i L) / Real.log L) atTop (𝓝 1) ∧
          ∀ δ : ℝ, 0 < δ →
            Tendsto (fun L : ℕ => I v g i L / (L:ℝ)^(1+δ)) atTop (𝓝 0) ∧
            Tendsto (fun L : ℕ => J v g i L / (L:ℝ)^(1+δ)) atTop (𝓝 0) := by
  obtain ⟨s,G,_,c,_,hs,hg,_,hc,_,h⟩ := common_winding
  obtain ⟨t,δ,_,hd,ht⟩ := Mott.Profile.scale_wedge
  refine ⟨max s t,max G δ⁻¹,c,hs.trans (le_max_left _ _),hg.trans (le_max_left _ _),hc,?_⟩
  intro v hv g hG hS
  obtain ⟨hG,hd'⟩ := max_le_iff.mp hG
  obtain ⟨hs',ht'⟩ := max_le_iff.mp hS
  have hg' : 0 < g := by linarith
  obtain ⟨a,ha⟩ := ht _ ht' _ (inv_pos.mpr hg') ((inv_le_comm₀ hg' hd).mpr hd')
    v g hv hg' rfl (exchange_time v hg')
  obtain ⟨_,_,_,hw,_⟩ := h v hv g hG hs'
  have hp : 0 < c * (2*v/g) := by positivity
  have hu : ∀ᶠ L : ℕ in atTop, ∀ i, c*(2*v/g) ≤ -J v g i L / L ∧
      -J v g i L / L ≤ I v g i L / L ∧ I v g i L / L ≤ (Nat.log 2 L:ℝ)^a := by
    filter_upwards [ha,hw,eventually_gt_atTop 0] with L hl hx hL
    intro i
    obtain ⟨_,hj,_,hz,_⟩ := hx.2.2 i
    refine ⟨by rw [neg_div]; linarith only [hj],div_le_div_of_nonneg_right ?_ (by positivity),?_⟩
    · linarith only [split hv.le hg' i L,hz]
    rw [div_le_iff₀ (by positivity),mul_comm]
    exact hl i
  refine ⟨a,hu,fun i => ?_⟩
  have hi := hu.mono fun L h => And.intro ((h i).1.trans (h i).2.1) (h i).2.2
  have hj := hu.mono fun L h => And.intro (h i).1 ((h i).2.1.trans (h i).2.2)
  refine ⟨power_one hp hi,power_one (x := fun L => -J v g i L) hp hj,fun δ hδ => ?_⟩
  have h₀ (x : ℕ → ℝ) (hh : ∀ᶠ L : ℕ in atTop, c*(2*v/g) ≤ x L / L ∧
      x L / L ≤ (Nat.log 2 L:ℝ)^a) : Tendsto (fun L : ℕ => x L / (L:ℝ)^(1+δ)) atTop (𝓝 0) := by
    apply less_than_power (a := a) hδ
    filter_upwards [hh,eventually_gt_atTop 0] with L hL hl
    exact ⟨le_trans (by positivity) ((le_div_iff₀ (by positivity)).mp hL.1),hL.2⟩
  exact ⟨h₀ _ hi,by simpa only [neg_div,neg_neg,neg_zero] using (h₀ (fun L => -J v g i L) hj).neg⟩

end Sweep
