module

public import Sweep.PoleResult
public import Sweep.ScaleResult

/-! # Linear winding bounds in the strong-coupling exchange phase -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep

variable {L n : ℕ} {v g : ℝ}

theorem linear_result :
    ∃ σ G c : ℝ, 2048 ≤ σ ∧ 10^19 ≤ G ∧ 0 < c ∧
      ∀ v > (0:ℝ), ∀ g ≥ G, σ ≤ 2*v/g → ∃ A : ℝ, 0 < A ∧
        ∀ᶠ L : ℕ in atTop, ∀ i : Axis, c*(2*v/g) ≤ -J v g i L / L ∧
          -J v g i L / L ≤ I v g i L / L ∧ I v g i L / L ≤ A := by
  obtain ⟨s,G,hs,hG,h⟩ := Mott.Profile.Setup.build
  obtain ⟨t,H,c,_,_,hc,he⟩ := exponent_one
  refine ⟨max s t,max G H,c,hs.trans (le_max_left _ _),hG.trans (le_max_left _ _),hc,?_⟩
  intro v hv g hg hv'
  obtain ⟨hg₀,hg₁⟩ := max_le_iff.mp hg
  obtain ⟨hs₀,hs₁⟩ := max_le_iff.mp hv'
  obtain ⟨B⟩ := h v hv g hg₀ hs₀
  obtain ⟨A,hA,hu⟩ := B.upper
  obtain ⟨_,hl,_⟩ := he v hv g hg₁ hs₁
  refine ⟨A,hA,?_⟩
  filter_upwards [hl,hu] with L h₀ h₁
  exact fun i => ⟨(h₀ i).1,(h₀ i).2.1,h₁ i⟩

end Sweep
