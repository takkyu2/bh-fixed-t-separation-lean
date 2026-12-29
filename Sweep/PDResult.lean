module

public import Sweep.PDPass

/-! # All fixed superlinear ℓᵖ spaces see the same scaled Poisson–Dirichlet law -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep

variable {L n : ℕ} {v g : ℝ}

open PD3 MeasureTheory
variable {I : Type} [Fintype I] [DecidableEq I] {d : I → ℕ} {k r : ℕ}

/-- Weak convergence in the norm topology for a given real exponent p > 1. -/
def RankLimit (v g p : ℝ) (hp : 1 < p) : Prop :=
  letI : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp.le⟩
  ∀ φ : lp (fun _ : ℕ => ℝ) (ENNReal.ofReal p) → ℝ, Continuous φ →
    Integrable (fun u => φ (PD3.pack p (fun i => θminus v g * PD3.pd u i))) PD3.sticks ∧
    Tendsto (fun L => ∑ σ : Perm L, law v g σ * φ (PD3.pack p (ranked σ))) atTop
      (𝓝 (∫ u, φ (PD3.pack p (fun i => θminus v g * PD3.pd u i)) ∂PD3.sticks))

theorem pd_wedge :
    (∀ L : ℕ, 0 < L → ∀ π : Perm L, Antitone (ranked π) ∧
      (∀ i, 0 ≤ ranked π i) ∧ HasSum (ranked π) 1) ∧
    (∀ᵐ u ∂PD3.sticks, HasSum (PD3.pd u) 1) ∧
    ∃ σ G : ℝ, 2048 ≤ σ ∧ 10^19 ≤ G ∧
      ∀ v > (0:ℝ), ∀ g ≥ G, σ ≤ 2*v/g →
        31/32 ≤ θminus v g ∧ θminus v g = θplus v g ∧ θplus v g < 1 ∧
        ∀ p : ℝ, ∀ hp : 1 < p,
          (∀ L : ℕ, ∀ π : Perm L, Memℓp (ranked π) (ENNReal.ofReal p)) ∧
          (∀ u : PD3.Sticks, Memℓp (fun i => θminus v g * PD3.pd u i) (ENNReal.ofReal p)) ∧
          RankLimit v g p hp := by
  refine ⟨?_,pd_mass,?_⟩
  · intro L hL π
    have : NeZero L := ⟨hL.ne'⟩
    exact ⟨descending_anti _,descending_nonneg _,ranked_mass π⟩
  obtain ⟨σ,G,hσ,hG,h⟩ := uniform_reading
  refine ⟨σ,G,hσ,hG,?_⟩
  intro v hv g hg hs
  obtain ⟨hl,he,hu,hr⟩ := h v hv g hg hs
  have hθ : θminus v g ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith,he.trans_le hu.le⟩
  refine ⟨hl,he,hu,?_⟩
  intro p hp
  refine ⟨fun L π => Simplex.member hp (empirical π),
    fun u => Simplex.member hp (limiting hθ u),?_⟩
  let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp.le⟩
  intro φ hφ
  let y : C(Simplex.Space,ℝ) := ⟨fun x => φ (pack p x.val),
    hφ.comp (Simplex.continuous_pack hp)⟩
  exact ⟨eval_int (limiting_meas hθ) y,rank_pass hv.le (by linarith) hr hθ y⟩

end Sweep
