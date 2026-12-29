module

public import Sweep.MovingMass
public import Sweep.CommonWinding
public import Sweep.LongBalance

/-! # The square length threshold and the common infinite-cycle mass at moving cutoffs -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep

variable {L n : ℕ} {v g : ℝ}


theorem square_mass :
    ∃ σ G : ℝ, 2048 ≤ σ ∧ 10^19 ≤ G ∧
      ∀ v > (0:ℝ), ∀ g ≥ G, σ ≤ 2*v/g →
        31/32 ≤ θminus v g ∧ θminus v g = θplus v g ∧ θplus v g < 1 ∧
        Tendsto (fun L => tail v g (L^2) L) atTop (𝓝 (θminus v g)) ∧
        ∀ k : ℕ → ℕ, Tendsto k atTop atTop →
          (∃ p : ℕ, 0 < p ∧ ∀ᶠ L : ℕ in atTop, (k L)^p * L ≤ (L^3)^p) →
          Tendsto (fun L => tail v g (k L) L) atTop (𝓝 (θminus v g)) := by
  obtain ⟨σ,G,hσ,hG,h⟩ := moving_mass
  obtain ⟨s,D,_,_,_,_,_,_,_,_,h'⟩ := common_winding
  refine ⟨max σ s,max G D,hσ.trans (le_max_left _ _),hG.trans (le_max_left _ _),?_⟩
  intro v hv g hg hs
  obtain ⟨hg,hg'⟩ := max_le_iff.mp hg
  obtain ⟨hs,hs'⟩ := max_le_iff.mp hs
  have hg₀ : 0 < g := by linarith
  have hv' : 1 ≤ v := by nlinarith only [hG.trans hg,(le_div_iff₀ hg₀).mp (hσ.trans hs)]
  have hi := incomplete hv.le hg₀.le
  have hh := h v hv g hg hs
  refine ⟨(h' v hv g hg' hs').2.1,(ordinary_limits hv' (hG.trans hg)).2,
    hi.1.trans_lt hi.2,hh _ (tendsto_pow_atTop (by decide : 2 ≠ 0)) ?_,hh⟩
  exact ⟨1,by decide,Eventually.of_forall fun L => by simp only [pow_one,pow_succ L 2]; exact le_rfl⟩

end Sweep

