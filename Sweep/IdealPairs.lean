module

public import Sweep.GroundLimit

/-! # Two marked labels and the tails above arbitrary mesoscopic lengths -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep

variable {L n : ℕ} {v g : ℝ}

namespace Bose

variable {X : Type} [Fintype X] {w : X → ℝ} {m j : ℕ}


theorem ideal_pairs (hv : 2^45 ≤ v) :
    Tendsto (P₂ v 0) atTop (𝓝 (idealMass v ^ 2 / 2)) := by
  have hc : Tendsto (fun L : ℕ => couple (mode (L := L) v) (L^3) / ((L^3:ℕ):ℝ)^2)
      atTop (𝓝 (idealMass v ^ 2 / 2)) := by
    have he := (pairs_limit hv).add (thermal_variance (cool hv))
    rw [add_zero] at he
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (pairs_limit hv) he ?_ ?_ <;>
      filter_upwards [eventually_gt_atTop 0] with L hl <;>
      have : NeZero L := ⟨hl.ne'⟩
    · exact div_le_div_of_nonneg_right (couple_bounds (mode_q L v) _).1 (sq_nonneg _)
    rw [← add_div]
    exact div_le_div_of_nonneg_right (couple_bounds (mode_q L v) _).2 (sq_nonneg _)
  have he := hc.div ((tendsto_const_nhds (x := (1:ℝ))).sub inverse_volume)
    (by norm_num)
  rw [sub_zero,div_one] at he
  apply he.congr'
  filter_upwards [eventually_gt_atTop 0] with L hl
  rw [free_pair hl,Pi.div_apply,div_div]
  congr 1
  field_simp

theorem ideal_growing (hv : 2^45 ≤ v) {k : ℕ → ℕ}
    (hk : Tendsto k atTop atTop)
    (hs : Tendsto (fun L => (k L:ℝ) / ((L^3:ℕ):ℝ)) atTop (𝓝 0)) :
    Tendsto (fun L => tail v 0 (k L) L) atTop (𝓝 (idealMass v)) := by
  let f := fun L j => (if k L ≤ j then q (mode (L := L) v) j else 0) / ((L^3:ℕ):ℝ)
  have h (j : ℕ) : Tendsto (fun L => f L j) atTop (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [hk.eventually (eventually_gt_atTop j)] with L h
    simp [f,h.not_ge]
  have hb (L : ℕ) (hl : 0 < L) (j : ℕ) (_ : j < L^3) :
      |f L j| ≤ (1000/v)*sieve j := by
    have : NeZero L := ⟨hl.ne'⟩
    unfold f
    split
    · rw [abs_of_nonneg (div_nonneg (mode_q _ _ _) (by positivity))]
      exact norm_q hl (cool hv) j
    rw [zero_div,abs_zero]
    exact mul_nonneg (by positivity) (sieve_pos _).le
  have he := (primary_limit hv).add
    (growing_sum f (fun _ => 0) (by positivity : 0 ≤ 1000/v) h hb)
  have hd := (primary_limit hv).sub hs
  rw [sub_zero] at hd
  rw [tsum_zero,add_zero] at he
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hd he ?_ ?_ <;>
    filter_upwards [eventually_gt_atTop 0] with L hl <;>
    have : NeZero L := ⟨hl.ne'⟩
  · rw [free_tail hl,← sub_div]
    exact div_le_div_of_nonneg_right (above_bounds (mode_q L v) _ _).1 (by positivity)
  unfold f
  rw [free_tail hl,← sum_div,← add_div]
  exact div_le_div_of_nonneg_right (above_bounds (mode_q L v) _ _).2 (by positivity)

theorem ideal_square (hv : 2^45 ≤ v) :
    Tendsto (fun L : ℕ => tail v 0 (L^2) L) atTop (𝓝 (idealMass v)) := by
  apply ideal_growing hv (tendsto_pow_atTop (by decide))
  apply (tendsto_const_nhds (x := (1:ℝ)) |>.div_atTop
    (tendsto_natCast_atTop_atTop (R := ℝ))).congr'
  filter_upwards [eventually_gt_atTop 0] with L hl
  push_cast
  field_simp


end Bose
end Sweep
