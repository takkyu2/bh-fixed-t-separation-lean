module

public import Sweep.ResponseTail
public import Sweep.FixedLength

/-! # The ordinary thermodynamic limit of the ideal stiffness -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep

variable {L n : ℕ} {v g : ℝ}

namespace Bose

variable {X : Type} [Fintype X] {w : X → ℝ} {m j : ℕ}


theorem discrepancy_zero (v : ℝ) (i : Axis) (j : ℕ) :
    Tendsto (fun L => discrepancy v i L j) atTop (𝓝 0) := by
  have h := ((fixed_response v i j).sub
    ((tendsto_const_nhds (x := (2:ℝ))).div_atTop volume_top)).abs
  simp only [sub_zero,abs_zero,← sub_div] at h
  have hn := h.neg
  rw [neg_zero] at hn
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hn h ?_ ?_ <;>
    filter_upwards [eventually_gt_atTop 0] with L hl
  · exact (abs_le.mp (discrepancy_abs hl v i j)).1
  exact (abs_le.mp (discrepancy_abs hl v i j)).2

theorem ideal_response (hv : 2^45 ≤ v) (i : Axis) :
    Tendsto (Y v 0 i) atTop (𝓝 (2 * idealMass v)) := by
  have hd := growing_sum (discrepancy v i) (fun _ => 0)
    (by positivity : 0 ≤ 8*(1000/(v/2))) (discrepancy_zero v i)
    (fun _ hl j _ => discrepancy_le hl hv i j)
  have h := hd.add ((primary_limit hv).const_mul 2)
  rw [tsum_zero,zero_add] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with L hl
  rw [free_stiffness hl (by positivity),responseSum,primary,sum_div,sum_div,mul_sum,
    ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  unfold discrepancy
  ring


end Bose
end Sweep
