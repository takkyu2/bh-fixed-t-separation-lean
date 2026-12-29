module

public import Sweep.LengthWindow

/-! # Uniform tail profile, all subvolume cutoffs and the mean count in macroscopic windows -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep

variable {L n : ℕ} {v g : ℝ}


theorem full_lengths :
    ∃ σ G : ℝ, 2048 ≤ σ ∧ 10^19 ≤ G ∧
      ∀ v > (0:ℝ), ∀ g ≥ G, σ ≤ 2*v/g →
        31/32 ≤ θminus v g ∧ θminus v g = θplus v g ∧ θplus v g < 1 ∧
        (∀ φ : ℝ → ℝ, Continuous φ →
          Tendsto (fun L => ∑ π : Perm L, law v g π *
            ∑ C ∈ cycles π, ((C.card:ℝ)/(L^3:ℕ)) * φ ((C.card:ℝ)/(L^3:ℕ))) atTop
              (𝓝 ((1-θminus v g) * φ 0 + ∫ x in (0:ℝ)..θminus v g, φ x))) ∧
        (∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ L ≥ M, ∀ k ≥ M,
          |tail v g k L - max (θminus v g - (k:ℝ)/(L^3:ℕ)) 0| < ε) ∧
        (∀ k : ℕ → ℕ, Tendsto k atTop atTop →
          Tendsto (fun L => (k L:ℝ)/(L^3:ℕ)) atTop (𝓝 0) →
            Tendsto (fun L => tail v g (k L) L) atTop (𝓝 (θminus v g)) ∧
            ∀ p : ℝ, 0 < p →
              Tendsto (fun L => ∑ π : Perm L, law v g π * |fraction (k L) π - θminus v g|^p)
                atTop (𝓝 0)) ∧
        ∀ a b : ℝ, 0 < a → a ≤ b → b ≤ θminus v g →
          Tendsto (fun L => ∑ π : Perm L, law v g π *
            ∑ C ∈ cycles π, if (C.card:ℝ)/(L^3:ℕ) ∈ Set.Ioc a b then (1:ℝ) else 0)
            atTop (𝓝 (Real.log (b/a))) := by
  obtain ⟨σ,G,hσ,hG,h⟩ := uniform_reading
  refine ⟨σ,G,hσ,hG,?_⟩
  intro v hv g hg hs
  obtain ⟨hl,he,hu,hr⟩ := h v hv g hg hs
  have hθ : θminus v g ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith,he.trans_le hu.le⟩
  have hg' : 0 < g := by linarith
  have hv' : 1 ≤ v := by nlinarith only [hG.trans hg,(le_div_iff₀ hg').mp (hσ.trans hs)]
  refine ⟨hl,he,hu,fun _ hc => Length.weak hv.le hg'.le hθ hr hc,
    fun _ hε => Length.uniform hv.le hg'.le hθ he hr hε,?_,
    fun _ _ ha hab hb => Length.window hv.le hg'.le hθ hr ha hab hb⟩
  intro k hk hk'
  have ht := Length.moving hv.le hg'.le hθ he hr hk (N := id) tendsto_id le_rfl hk'
  rw [sub_zero,max_eq_left hθ.1] at ht
  exact ⟨ht,mass_moment hv' (hG.trans hg) hk ht⟩

end Sweep
