module

public import Sweep.Wedge
public import Sweep.SharpRight

/-! # The three guaranteed regions on a single fixed-temperature line -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep

variable {L n : ℕ} {v g : ℝ}


theorem simultaneous :
    ∃ σ G v₀ p A c : ℝ, 2048 ≤ σ ∧ 10^19 ≤ G ∧ 2^45 ≤ v₀ ∧ 0 < p ∧ 0 < A ∧ 0 < c ∧
      ∀ v ≥ v₀, 2*G ≤ 2*v/σ ∧
        (∀ i, 1/2^26 ≤ sSup (sf v i) ∧ sSup (sf v i) ≤ 10^19 ∧ G < 2*v/σ ∧
          2*v/σ ≤ sSup (macroscopic v) ∧ sSup (macroscopic v) ≤ sSup (infiniteCycles v) ∧
          sSup (infiniteCycles v) ≤ 2*v/Real.log (9/7) ∧
          ∀ t : ℝ, 0 < t → t * sSup (sf v i) < t * sSup (macroscopic v)) ∧
        (∀ g ∈ Set.Icc (1/2^27) (1/2^26), ∀ i, 161/100 ≤ liminf (Y v g i) atTop) ∧
        (∀ g ≥ G, ∀ i, Tendsto (Y v g i) atTop (𝓝 0)) ∧
        (∀ g ∈ Set.Icc G (2*v/σ),
          p ≤ Pminus v g ∧ 31/32 ≤ θminus v g ∧ 31/32 ≤ θplus v g ∧
          (∀ᶠ L : ℕ in atTop, p ≤ P₂ v g L ∧ 31/32 ≤ tail v g (L^2) L) ∧
          ∀ i, g ∈ normal v i ∧ Tendsto (Y v g i) atTop (𝓝 0)) ∧
        ∀ g ≥ 2*v/Real.log (9/7), θminus v g = 0 ∧ θplus v g = 0 ∧
          Tendsto (P₂ v g) atTop (𝓝 0) ∧ (∀ i, Tendsto (Y v g i) atTop (𝓝 0)) ∧
          ∀ L : ℕ, 3 ≤ L → ∀ k, tail v g k L ≤ A * Real.exp (-c*k) := by
  obtain ⟨σ,D,u,p,hσ,_,hu,hp,h⟩ := common_wedge
  obtain ⟨S,a,_,_,hy⟩ := sharp_T0
  obtain ⟨A,c,b,hA,hc,_,hr⟩ := sharp_right
  let G := max (10^19) D
  have hd : 10^19 ≤ G := le_max_left _ _
  refine ⟨σ,G,max u (max a (max b (σ*G))),p,A,c,hσ,hd,hu.trans (le_max_left _ _),
    hp,hA,hc,?_⟩
  intro v hv
  obtain ⟨hv,hv'⟩ := max_le_iff.mp hv
  obtain ⟨ha,hb,he⟩ := (max_le_iff.mp hv').imp_right max_le_iff.mp
  have ht : 2*G ≤ 2*v/σ := (le_div_iff₀ (by linarith : 0 < σ)).mpr (by linarith only [he])
  have hf : G < 2*v/σ := (show G < 2*G by linarith only [hd]).trans_le ht
  have hh (g) (hg : g ∈ Set.Icc G (2*v/σ)) :=
    (h v hv).2 g ⟨(le_max_right _ _).trans hg.1,hg.2⟩
  refine ⟨ht,?_,fun _ hg i => (weak_limit (hu.trans hv) hg i).1,
    fun _ hg => (insulating (by linarith only [hu,hv]) (hd.trans hg)).2,hh,?_⟩
  · intro i
    obtain ⟨h₁,h₂,_,_,_,h₅,h₆⟩ := hy v ha i
    have hn := ((hh _ ⟨hf.le,le_rfl⟩).2.2.2.2 i).1
    have hm := (bounds_of_normal (hu.trans hv) i hn).1
    exact ⟨h₁,h₂,hf,hm,h₅,h₆,fun _ ht =>
      mul_lt_mul_of_pos_left (((h₂.trans hd).trans_lt hf).trans_le hm) ht⟩
  intro g hg
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hr v hb g hg
  exact ⟨h₃,h₂,h₄,h₅,fun _ hL => (h₁ _ hL).1⟩

end Sweep
