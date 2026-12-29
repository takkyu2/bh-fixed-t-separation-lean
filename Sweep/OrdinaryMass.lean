module

public import Sweep.CanonicalTails

/-! # The ordinary iterated thermodynamic limit of the cycle mass in the strong-coupling region -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep

variable {L n : ℕ} {v g : ℝ}

theorem finite_cut_limit (hv : 1 ≤ v) (hg : 10^19 ≤ g) (k : ℕ) :
    ∃ a : ℝ, Tendsto (tail v g k) atTop (𝓝 a) := by
  have hp : 0 < g := by linarith
  induction k with
  | zero =>
    refine ⟨1,tendsto_const_nhds.congr' ?_⟩
    exact (eventually_ge_atTop 1).mono fun L hl =>
      (zero_tail (by linarith : 0 ≤ v) hp.le hl).symm
  | succ k ih =>
    obtain ⟨a,ha⟩ := ih
    obtain ⟨b,hb⟩ := Mott.Tags.strong_limit hv hg k
    exact ⟨a-b,(ha.sub hb).congr fun L => (tail_step v hp k L).symm⟩

theorem ordinary_limits (hv : 1 ≤ v) (hg : 10^19 ≤ g) :
    (∃ f : ℕ → ℝ, (∀ k, Tendsto (tail v g k) atTop (𝓝 (f k))) ∧
      Tendsto f atTop (𝓝 (θminus v g))) ∧ θminus v g = θplus v g := by
  have hu (k : ℕ) : Tendsto (tail v g k) atTop (𝓝 (liminf (tail v g k) atTop)) := by
    obtain ⟨a,ha⟩ := finite_cut_limit hv hg k
    rwa [ha.liminf_eq]
  refine ⟨⟨_,hu,θminus_limit (by linarith) (by linarith)⟩,?_⟩
  exact congrArg iInf (funext fun k => (hu k).limsup_eq.symm)

end Sweep

