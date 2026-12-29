module

public import Sweep.IdealCurrent
public import Sweep.IdealCross
public import Sweep.StationaryMass

/-! # Simultaneous positive stiffness and macroscopic exchange at the free endpoint -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep

variable {L n : ℕ} {v g : ℝ}

namespace Bose

variable {X : Type} [Fintype X] {w : X → ℝ} {m j : ℕ}


theorem endpoint {v : ℝ} (hv : 2^45 ≤ v) :
    Summable (idealTerm v) ∧ 31/32 ≤ idealMass v ∧ idealMass v < 1 ∧
    θminus v 0 = idealMass v ∧ θplus v 0 = idealMass v ∧
    (∀ k, Tendsto (tail v 0 k) atTop (𝓝 (1 - ∑ j ∈ range k, idealTerm v j))) ∧
    (∀ k : ℕ → ℕ, Tendsto k atTop atTop →
      Tendsto (fun L => (k L:ℝ) / ((L^3:ℕ):ℝ)) atTop (𝓝 0) →
      Tendsto (fun L => tail v 0 (k L) L) atTop (𝓝 (idealMass v))) ∧
    Tendsto (fun L : ℕ => tail v 0 (L^2) L) atTop (𝓝 (idealMass v)) ∧
    Tendsto (P₂ v 0) atTop (𝓝 (idealMass v ^ 2 / 2)) ∧ 0 ∈ macroscopic v ∧
    ∀ i, 0 ∈ sf v i ∧ Tendsto (Y v 0 i) atTop (𝓝 (2 * idealMass v)) ∧
      (∀ L, J v 0 i L = 0 ∧ I v 0 i L = total v 0 i L) ∧
      Tendsto (fun L : ℕ => I v 0 i L / L) atTop (𝓝 (2*v*idealMass v)) := by
  have hp : 0 ≤ v := by positivity
  have hq := ideal_bound hv
  have hx : 0 < idealMass v := by linarith only [hq]
  obtain ⟨hm,hn⟩ := ideal_infinite hv
  obtain ⟨ha,hb⟩ := incomplete hp (le_refl 0)
  refine ⟨ideal_summable (cool hv),hq,hn ▸ (ha.trans_lt hb),hm,hn,
    ideal_fixed hv,fun _ hk hs => ideal_growing hv hk hs,ideal_square hv,ideal_pairs hv,
    ⟨le_rfl,?_⟩,fun i => ⟨⟨le_rfl,?_⟩,ideal_response hv i,
      fun L => ⟨ideal_cross v i L,ideal_individual hp i L⟩,?_⟩⟩
  · rw [Pminus,(ideal_pairs hv).liminf_eq]
    positivity
  · rw [Yplus,(ideal_response hv i).limsup_eq]
    positivity
  have h := (ideal_response hv i).const_mul v
  rw [show v * (2 * idealMass v) = 2*v*idealMass v by ring] at h
  apply h.congr
  intro L
  rw [ideal_individual hp,Y]
  field_simp


end Bose
end Sweep
