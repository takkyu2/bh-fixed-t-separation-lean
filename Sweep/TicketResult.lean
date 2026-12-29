module

public import Sweep.TicketHalf
public import Sweep.TicketWedge

/-! # Two-sided bounds for actual pairings at fixed positive temperature -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep

variable {L n : ℕ} {v g : ℝ}

theorem two_sides :
    ∃ σ G p : ℝ, 2048 ≤ σ ∧ 10^19 ≤ G ∧ 0 < p ∧
      ∀ v > (0:ℝ), ∀ g ≥ G, σ ≤ 2*v/g →
        31/32 ≤ θminus v g ∧ θminus v g = θplus v g ∧ θplus v g < 1 ∧
        p ≤ Pminus v g ∧ limsup (P₂ v g) atTop ≤ (θminus v g)^2/2 := by
  obtain ⟨a,b,ha,hb,h⟩ := square_mass
  obtain ⟨s,d,p,_,_,_,_,hp,_,_,hw⟩ := common_winding
  obtain ⟨x,r,_,_,hr,_,ht⟩ := Mott.Marked.all_budgets
  refine ⟨max a (max s x),max b (max d r⁻¹),p,ha.trans (le_max_left _ _),
    hb.trans (le_max_left _ _),hp,?_⟩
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
  exact ⟨hm,he,hu,(hw v hv g hd hs').1,half_at_point hv' (hb.trans hg) ht' hl
    (fun δ hδ Z hZ C hC =>
      ht _ hx _ (inv_pos.mpr hg₀) hr' δ hδ Z hZ C hC _ ht'.le)⟩

end Sweep
