module

public import Sweep.GrainUniform
public import Sweep.PhaseEdges

/-! # Length distribution of the canonical individual winding with the common response coefficient -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep

variable {L n : ℕ} {v g : ℝ}


open Grains

theorem winding_profile :
    ∃ σ G c A : ℝ, 2048 ≤ σ ∧ 10^19 ≤ G ∧ 0 < c ∧ 0 < A ∧
      ∀ v > (0:ℝ), ∀ g ≥ G, σ ≤ 2*v/g → ∃ κ : ℝ, 0 < κ ∧
        c*(2*v/g) ≤ κ ∧ 4*c/g ≤ 2*κ/v ∧
        31/32 ≤ θminus v g ∧ θminus v g < 1 ∧
        (∀ᶠ L : ℕ in atTop, ∀ i, 0 ≤ total v g i L ∧ total v g i L ≤ A * Real.exp (-(L:ℝ))) ∧
        ∀ i : Axis, Tendsto (Y v g i) atTop (𝓝 0) ∧
          Tendsto (fun L : ℕ => J v g i L / L) atTop (𝓝 (-κ)) ∧
          Tendsto (fun L : ℕ => (I v g i L - J v g i L) / (v*L)) atTop (𝓝 (2*κ/v)) ∧
          (∀ φ : ℝ → ℝ, Continuous φ →
            Tendsto (fun L : ℕ => test v g φ i L/L) atTop
              (𝓝 (2*κ * ∫ x in (0:ℝ)..1, (1-x)*φ (θminus v g*x)))) ∧
          ∀ ε : ℝ, 0 < ε → ∀ᶠ L : ℕ in atTop, ∀ ρ ∈ Set.Icc (0:ℝ) 1,
            |macroI v g ρ i L/L - κ*(max (1-ρ/θminus v g) 0)^2| < ε := by
  obtain ⟨s,B,c,A,hs,hB,hc,hA,h⟩ := phase_response
  obtain ⟨u,D,_,_,hu⟩ := Mott.Profile.Setup.build
  obtain ⟨w,F,_,_,hw⟩ := residue_wedge
  refine ⟨max s (max u w),max B (max D F),c,A,hs.trans (le_max_left _ _),
    hB.trans (le_max_left _ _),hc,hA,?_⟩
  intro v hv g hg ht
  simp only [max_le_iff] at hg ht
  obtain ⟨κ,hκ,h₀,h₁,he,hi⟩ := h v hv g hg.1 ht.1
  obtain ⟨P⟩ := hu v hv g hg.2.1 ht.2.1
  obtain ⟨hl,hr,hd⟩ := hw v hv g hg.2.2 ht.2.2
  refine ⟨κ,hκ,h₀,h₁,hl,hr,he,?_⟩
  intro i
  obtain ⟨hI,hJ,hK,hY⟩ := hi i
  have hθ : 0 < θminus v g := by linarith only [hl]
  have hθ' : θminus v g ∈ Set.Icc (0:ℝ) 1 := ⟨hθ.le,hr.le⟩
  have hφ (φ : ℝ → ℝ) (hc : Continuous φ) := Grains.weak hv.le P.positive.le hθ' hκ.le hI
    (P.physical_moment hθ' hd i hI) hc
  exact ⟨hY,hJ,hK,hφ,fun _ hε => Grains.uniform hv.le P.positive.le hθ hκ.le hI hφ hε⟩

end Sweep
