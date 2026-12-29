module

public import Sweep.ThermalLimit

/-! # Concentration and the first two moments of the zero mode -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep

variable {L n : ℕ} {v g : ℝ}

namespace Bose

variable {X : Type} [Fintype X] {w : X → ℝ} {m j : ℕ}


theorem cost_limit (hv : 2^45 ≤ v) :
    Tendsto (fun L => varCost (mode (L := L) v) (L^3) / ((L^3:ℕ):ℝ)^2)
      atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (thermal_variance (cool hv)) ?_ ?_ <;>
    filter_upwards [eventually_gt_atTop 0] with L hl <;>
    have : NeZero L := ⟨hl.ne'⟩
  · exact div_nonneg (cost_nn (mode_q L v) _) (sq_nonneg _)
  exact div_le_div_of_nonneg_right (portion_spread (mode_q L v) (below hl hv)) (sq_nonneg _)

theorem primary_limit (hv : 2^45 ≤ v) :
    Tendsto (fun L => primary (mode (L := L) v) (L^3) / ((L^3:ℕ):ℝ))
      atTop (𝓝 (idealMass v)) := by
  let f := fun L => (primary (mode (L := L) v) (L^3) -
    (((L^3:ℕ):ℝ)-meanCount (mode (L := L) v) (L^3))) / ((L^3:ℕ):ℝ)
  have h : Tendsto (fun L => f L^2) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (cost_limit hv) (Eventually.of_forall fun _ => sq_nonneg _) ?_
    filter_upwards [eventually_gt_atTop 0] with L hl
    have : NeZero L := ⟨hl.ne'⟩
    unfold f
    rw [div_pow]
    exact div_le_div_of_nonneg_right (primary_variance (mode_q L v) _) (sq_nonneg _)
  have h' : Tendsto f atTop (𝓝 0) := by
    have hs := h.sqrt
    simp only [Real.sqrt_sq_eq_abs,Real.sqrt_zero] at hs
    have hn := hs.neg
    rw [neg_zero] at hn
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hn hs
      (fun _ => neg_abs_le _) (fun _ => le_abs_self _)
  have he := h'.add ((tendsto_const_nhds (x := (1:ℝ))).sub (thermal_average (cool hv)))
  rw [zero_add] at he
  apply he.congr'
  filter_upwards [eventually_gt_atTop 0] with L hl
  unfold f
  field_simp
  ring


theorem pairs_limit (hv : 2^45 ≤ v) :
    Tendsto (fun L => groundPairs (mode (L := L) v) (L^3) / ((L^3:ℕ):ℝ)^2)
      atTop (𝓝 (idealMass v ^ 2 / 2)) := by
  have h := (tendsto_const_nhds (x := (1:ℝ))).sub (thermal_average (cool hv))
  have hp := primary_limit hv
  have he := ((((cost_limit hv).add ((h.const_mul 2).mul hp)).sub (h.pow 2)).sub
    (hp.mul inverse_volume)).div_const 2
  change Tendsto _ _ (𝓝 ((0+2*idealMass v*idealMass v-idealMass v^2-idealMass v*0)/2)) at he
  rw [show (0+2*idealMass v*idealMass v-idealMass v^2-idealMass v*0)/2 =
    idealMass v^2/2 by ring] at he
  apply he.congr'
  filter_upwards [eventually_gt_atTop 0] with L hl
  have : NeZero L := ⟨hl.ne'⟩
  have hh := identity (mode_q L v) (L^3)
  field_simp
  linarith only [hh]


end Bose
end Sweep
