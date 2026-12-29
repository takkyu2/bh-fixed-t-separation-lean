module

public import Sweep.PairSharp
public import Sweep.MassMoments

/-! # All fixed positive moments at the square threshold and beyond -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep

variable {L n : ℕ} {v g : ℝ}


theorem concentrated_wedge :
    ∃ σ G : ℝ, 2048 ≤ σ ∧ 10^19 ≤ G ∧
      ∀ v > (0:ℝ), ∀ g ≥ G, σ ≤ 2*v/g →
        31/32 ≤ θminus v g ∧ θminus v g = θplus v g ∧ θplus v g < 1 ∧
        (∀ p : ℝ, 0 < p →
          Tendsto (fun L => ∑ π : Perm L, law v g π * |fraction (L^2) π - θminus v g|^p)
            atTop (𝓝 0)) ∧
        ∀ k : ℕ → ℕ, Tendsto k atTop atTop →
          (∃ q : ℕ, 0 < q ∧ ∀ᶠ L : ℕ in atTop, (k L)^q * L ≤ (L^3)^q) →
          ∀ p : ℝ, 0 < p →
            Tendsto (fun L => ∑ π : Perm L, law v g π * |fraction (k L) π - θminus v g|^p)
              atTop (𝓝 0) := by
  obtain ⟨σ,G,hσ,hG,h⟩ := square_mass
  refine ⟨σ,G,hσ,hG,fun v hv g hg hs => ?_⟩
  obtain ⟨ha,hb,hc,hd,he⟩ := h v hv g hg hs
  have hg' : 0 < g := by linarith
  have hv' : 1 ≤ v := by nlinarith only [hG.trans hg,(le_div_iff₀ hg').mp (hσ.trans hs)]
  exact ⟨ha,hb,hc,mass_moment hv' (hG.trans hg) (tendsto_pow_atTop (by decide : 2 ≠ 0)) hd,
    fun k hk ht => mass_moment hv' (hG.trans hg) hk (he k hk ht)⟩

theorem self_average (hv : 1 ≤ v) (hg : 10^19 ≤ g) :
    limsup (P₂ v g) atTop ≤ (θminus v g)^2 ∧
    ∀ k : ℕ, Tendsto (fun L => ∑ π : Perm L, law v g π * (fraction k π - tail v g k L)^2)
      atTop (𝓝 0) :=
  ⟨second_upper hv hg,fixed_scatter hv hg⟩

end Sweep
