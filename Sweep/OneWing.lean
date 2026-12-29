module

public import Sweep.CommonWinding
public import Sweep.StrongMass
public import Sweep.PDResult
public import Sweep.OrdinaryEdge

/-! # One choice of constants for exchange, ranked lengths and individual windings -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep

variable {L n : ℕ} {v g : ℝ}


theorem all_on_wedge :
    ∃ σ G c A : ℝ, 2048 ≤ σ ∧ 10^19 ≤ G ∧ 0 < c ∧ 0 < A ∧
      ∀ v > (0:ℝ), ∀ g ≥ G, σ ≤ 2*v/g →
        31/32 ≤ θminus v g ∧ θminus v g = θplus v g ∧ θplus v g < 1 ∧
        Tendsto (P₂ v g) atTop (𝓝 ((θminus v g)^2/2)) ∧ 961/2048 ≤ Pminus v g ∧
        (∀ p : ℝ, 0 < p →
          Tendsto (fun L => ∑ π : Perm L, law v g π * |fraction (L^2) π - θminus v g|^p)
            atTop (𝓝 0)) ∧
        (∀ p : ℝ, ∀ hp : 1 < p, RankLimit v g p hp) ∧
        (∀ᶠ L : ℕ in atTop, ∀ i, c*(2*v/g) ≤ I v g i L / L ∧
          J v g i L / L ≤ -(c*(2*v/g)) ∧ 4*c/g ≤ (I v g i L - J v g i L) / (v*L) ∧
          0 ≤ total v g i L ∧ total v g i L ≤ A * Real.exp (-(L:ℝ))) ∧
        ∀ i, g ∈ normal v i ∧ Tendsto (Y v g i) atTop (𝓝 0) ∧
          Tendsto (fun L : ℕ => J v g i L / I v g i L) atTop (𝓝 (-1)) := by
  obtain ⟨s,h,_,c,A,hs,hh,_,hc,hA,w⟩ := common_winding
  obtain ⟨s₁,h₁,_,_,u⟩ := exact_pair_limit
  obtain ⟨s₂,h₂,_,_,q⟩ := concentrated_wedge
  obtain ⟨s₃,h₃,_,_,b⟩ := pd_wedge.2.2
  refine ⟨max s (max s₁ (max s₂ s₃)),max h (max h₁ (max h₂ h₃)),c,A,
    hs.trans (le_max_left _ _),hh.trans (le_max_left _ _),hc,hA,?_⟩
  intro v hv g hg ht
  simp only [max_le_iff] at hg ht
  obtain ⟨_,_,_,hL,hy⟩ := w v hv g hg.1 ht.1
  obtain ⟨hl,he,hu,hp,hp'⟩ := u v hv g hg.2.1 ht.2.1
  have hq := q v hv g hg.2.2.1 ht.2.2.1
  have hb := b v hv g hg.2.2.2 ht.2.2.2
  exact ⟨hl,he,hu,hp',hp,hq.2.2.2.1,fun p h => (hb.2.2.2 p h).2.2,
    hL.mono fun _ h => h.2.2,hy⟩

end Sweep
