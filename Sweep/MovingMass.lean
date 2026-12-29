module

public import Sweep.NoMiddle
public import Sweep.OrdinaryMass
public import Sweep.Wedge

/-! # All diverging polynomially subextensive cutoffs give the same expected mass -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep

variable {L n : ℕ} {v g : ℝ}


theorem follow_cut (hv : 1 ≤ v) (hg : 10^19 ≤ g) (k : ℕ → ℕ)
    (hk : Tendsto k atTop atTop) (hb : ∀ η : ℝ, 0 < η → ∃ a,
      ∀ᶠ L : ℕ in atTop, tail v g a L - tail v g (k L) L ≤ η) :
    Tendsto (fun L => tail v g (k L) L) atTop (𝓝 (θminus v g)) := by
  have hv' : 0 ≤ v := by linarith
  have hg' : 0 ≤ g := by linarith
  obtain ⟨⟨f,hf,ht⟩,_⟩ := ordinary_limits hv hg
  apply tendsto_order.2
  constructor
  · intro x hx
    obtain ⟨η,hη,hh⟩ : ∃ η : ℝ, 0 < η ∧ x + η < θminus v g :=
      ⟨(θminus v g - x)/2,by linarith,by linarith⟩
    obtain ⟨a,ha⟩ := hb η hη
    have hθ : θminus v g ≤ f a := by
      rw [← (hf a).liminf_eq]
      exact ciInf_le ⟨0,Set.forall_mem_range.mpr (tail_limit_nonneg hv' hg')⟩ a
    filter_upwards [ha,(hf a).eventually (lt_mem_nhds (hh.trans_le hθ))] with L h h'
    linarith
  · intro x hx
    obtain ⟨a,ha⟩ := (ht.eventually (gt_mem_nhds hx)).exists
    filter_upwards [hk.eventually (eventually_ge_atTop a),
      (hf a).eventually (gt_mem_nhds ha)] with L he hl
    exact lt_of_le_of_lt (tail_anti hv' hg' L he) hl

theorem moving_mass :
    ∃ σ G : ℝ, 2048 ≤ σ ∧ 10^19 ≤ G ∧
      ∀ v > (0:ℝ), ∀ g ≥ G, σ ≤ 2*v/g →
        ∀ k : ℕ → ℕ, Tendsto k atTop atTop →
          (∃ p : ℕ, 0 < p ∧ ∀ᶠ L : ℕ in atTop, (k L)^p * L ≤ (L^3)^p) →
          Tendsto (fun L => tail v g (k L) L) atTop (𝓝 (θminus v g)) := by
  obtain ⟨σ,r,hσ,hr,h⟩ := Mott.Marked.no_middle
  refine ⟨σ,max (10^19) r⁻¹,hσ,le_max_left _ _,?_⟩
  intro v hv g hg hs k hk hp
  obtain ⟨p,hp,he⟩ := hp
  obtain ⟨hg,hg'⟩ := max_le_iff.mp hg
  have hg₀ : 0 < g := by linarith
  have hi : g⁻¹ ≤ r := by simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr hr) hg'
  have hv' : 1 ≤ v := by nlinarith only [hg,(le_div_iff₀ hg₀).mp (hσ.trans hs)]
  apply follow_cut hv' hg k hk
  intro η hη
  obtain ⟨a,ha⟩ := h _ hs _ (inv_pos.mpr hg₀) hi p hp η hη
  refine ⟨a,?_⟩
  filter_upwards [ha,he,hk.eventually (eventually_gt_atTop 0)] with L hL he' hk'
  rw [tail_eq v hg₀,tail_eq v hg₀,← exchange_time v hg₀]
  exact hL (k L) hk' he'

end Sweep

