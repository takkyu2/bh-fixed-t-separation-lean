module

public import Sweep.GrainWedge

/-! # Recovering the full linear coefficient without a microscopic cutoff -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep

variable {L n : ℕ} {v g : ℝ}


open Grains

theorem profile_response :
    ∃ σ G c A : ℝ, 2048 ≤ σ ∧ 10^19 ≤ G ∧ 0 < c ∧ 0 < A ∧
      ∀ v > (0:ℝ), ∀ g ≥ G, σ ≤ 2*v/g → ∃ κ : ℝ, 0 < κ ∧
        c*(2*v/g) ≤ κ ∧ 4*c/g ≤ 2*κ/v ∧
        (∀ᶠ L : ℕ in atTop, ∀ i, 0 ≤ total v g i L ∧ total v g i L ≤ A * Real.exp (-(L:ℝ))) ∧
        ∀ i : Axis, Tendsto (fun L : ℕ => I v g i L / L) atTop (𝓝 κ) ∧
          Tendsto (fun L : ℕ => J v g i L / L) atTop (𝓝 (-κ)) ∧
          Tendsto (fun L : ℕ => (I v g i L - J v g i L) / (v*L)) atTop (𝓝 (2*κ/v)) ∧
          Tendsto (Y v g i) atTop (𝓝 0) := by
  obtain ⟨s,B,c,A,hs,hB,hc,hA,h⟩ := winding_profile
  refine ⟨s,B,c,A,hs,hB,hc,hA,?_⟩
  intro v hv g hg ht
  obtain ⟨κ,hκ,hl,hr,_,_,he,hi⟩ := h v hv g hg ht
  refine ⟨κ,hκ,hl,hr,he,?_⟩
  intro i
  obtain ⟨hY,hJ,hK,_,hu⟩ := hi i
  refine ⟨Metric.tendsto_nhds.mpr ?_,hJ,hK,hY⟩
  intro ε hε
  filter_upwards [hu ε hε] with L hL
  rw [Real.dist_eq]
  simpa only [Grains.macro_zero,zero_div,sub_zero,max_eq_left zero_le_one,one_pow,mul_one]
    using hL 0 ⟨le_rfl,zero_le_one⟩

end Sweep
