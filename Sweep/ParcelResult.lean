module

public import Sweep.ParcelHalf

/-! # The ordinary same-cycle probability is one half of the squared long-cycle density -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep

variable {L n : ℕ} {v g : ℝ}


theorem exact_pair_limit :
    ∃ σ G : ℝ, 2048 ≤ σ ∧ 10^19 ≤ G ∧
      ∀ v > (0:ℝ), ∀ g ≥ G, σ ≤ 2*v/g →
        31/32 ≤ θminus v g ∧ θminus v g = θplus v g ∧ θplus v g < 1 ∧
        961/2048 ≤ Pminus v g ∧
        Tendsto (P₂ v g) atTop (𝓝 ((θminus v g)^2/2)) := by
  obtain ⟨a,b,ha,hb,h⟩ := square_mass
  obtain ⟨s,d,p,_,_,_,hw⟩ := two_sides
  obtain ⟨x,r,c,_,hr,ht⟩ := Mott.Profile.all_parcels
  refine ⟨max a (max s x),max b (max d r⁻¹),ha.trans (le_max_left _ _),
    hb.trans (le_max_left _ _),?_⟩
  intro v hv g hg hs
  obtain ⟨hg,hg'⟩ := max_le_iff.mp hg
  obtain ⟨hd,hi⟩ := max_le_iff.mp hg'
  obtain ⟨hs,hs'⟩ := max_le_iff.mp hs
  obtain ⟨hs',hx⟩ := max_le_iff.mp hs'
  obtain ⟨hm,he,hu,hl,_⟩ := h v hv g hg hs
  have hg₀ : 0 < g := by linarith
  have hv' : 1 ≤ v := by nlinarith only [hb.trans hg,(le_div_iff₀ hg₀).mp (ha.trans hs)]
  have ht' : 0 < θminus v g := by linarith only [hm]
  have hr' : g⁻¹ ≤ r := by simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr hr) hi
  have hlo := half_below hv' (hb.trans hg) hl (b := c) (fun δ hδ C hC =>
    ht _ hx _ (inv_pos.mpr hg₀) hr' δ hδ C hC _ ht'.le)
  have hhi := (hw v hv g hd hs').2.2.2.2
  refine ⟨hm,he,hu,le_trans ?_ hlo,tendsto_order.mpr ⟨?_,?_⟩⟩
  · nlinarith only [pow_le_pow_left₀ (by norm_num) hm 2]
  · intro y hy
    exact eventually_lt_of_lt_liminf (hy.trans_le hlo) (pair_lower hv.le hg₀.le)
  intro y hy
  exact eventually_lt_of_limsup_lt (hhi.trans_lt hy) (pair_upper hv.le hg₀.le)

end Sweep
