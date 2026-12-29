module

public import Sweep.WideEvent

/-! # Decreasing the two thresholds increases the probability -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep

variable {L n : ℕ} {v g : ℝ}

namespace Kernel

variable {i : Axis} {h : History L n} {A : Finset (Label L)} {d ρ q : ℝ}

theorem chance_mono (hv : 0 ≤ v) (hg : 0 ≤ g) {ρ' q' : ℝ} (hρ : ρ ≤ ρ') (hq : q ≤ q')
    (i : Axis) (L : ℕ) :
    chance v g ρ' q' i L ≤ chance v g ρ q i L := by
  refine hasSum_le (fun n => ?_) (chance_sum hv hg _ _ _ _) (chance_sum hv hg _ _ _ _)
  refine sum_le_sum fun h _ => mul_le_mul_of_nonneg_left ?_ (mass_nonneg hv hg h)
  simp only [wideHit]
  split
  · next hy =>
    obtain ⟨A,hA,ha,hw⟩ := hy
    have hx : crosses ρ q i h :=
      ⟨A,hA,(mul_le_mul_of_nonneg_right hρ (by positivity)).trans ha,hq.trans hw⟩
    rw [ite_eq_left hx]
  split <;> norm_num

end Kernel
end Sweep

