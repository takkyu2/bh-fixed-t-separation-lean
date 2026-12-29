module

public import Sweep.SampleReader

/-! # Uniform next-mark law at every fixed point of the strong-exchange wedge -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep

variable {L n : ℕ} {v g : ℝ}


open Mott.Profile Mott.Marks
variable {r b C d k : ℕ} {i j : Fin r} {τ : Equiv.Perm (Fin r)} {δ : ℝ}


theorem uniform_reading :
    ∃ σ G : ℝ, 2048 ≤ σ ∧ 10^19 ≤ G ∧
      ∀ v > (0:ℝ), ∀ g ≥ G, σ ≤ 2*v/g →
        31/32 ≤ θminus v g ∧ θminus v g = θplus v g ∧ θplus v g < 1 ∧
        ∀ r : ℕ, ∀ τ : Equiv.Perm (Fin r),
          Tendsto (nextLaw v g τ) atTop (𝓝 ((θminus v g)^r / r.factorial)) := by
  obtain ⟨a,b,ha,hb,h⟩ := square_mass
  obtain ⟨s,d,_,_,hw⟩ := exact_pair_limit
  obtain ⟨x,r,c,_,hr,ht⟩ := Mott.Profile.order_wedge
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
  have hr' : g⁻¹ ≤ r := by simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr hr) hi
  have hp := (hw v hv g hd hs').2.2.2.2
  have hf := all_symmetric hv' (hb.trans hg) hl hp (ht _ hx _ (inv_pos.mpr hg₀) hr')
  refine ⟨hm,he,hu,fun l τ => ?_⟩
  rw [nextLaw_eq]
  exact order_limit hv' (hb.trans hg) hl hf τ

end Sweep
