module

public import Sweep.BalanceSum

/-! # Canonical length and balance estimates without any constraint on coupling -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep

variable {L n : ℕ} {v g : ℝ}

namespace Kernel


variable {i : Axis} {h : History L n} {A : Finset (Label L)} {d : ℝ}

variable (hl : 0 < L) (hv : 0 < v) (hg : 0 ≤ g) (i : Axis)
include hl hv hg

theorem tail_turn :
    0 ≤ shortI v g (price v g) i L ∧ shortI v g (price v g) i L ≤ (L:ℝ)^3 * payment v g L := by
  refine ⟨tsum_nonneg fun _ => sum_nonneg fun h _ =>
    mul_nonneg (mass_nonneg hv.le hg h) (short_bounds _ _ h).1,?_⟩
  refine hasSum_le (fun n => ?_) (short_sum hv.le hg _ _ _) ((debt_hasSum v g L).mul_left _)
  rw [block,block,mul_sum]
  refine sum_le_sum fun h _ => ?_
  rw [mul_left_comm]
  by_cases hh : mass v g h = 0
  · simp [hh]
  exact mul_le_mul_of_nonneg_left (short_le hl hv.le hg hh i) (mass_nonneg hv.le hg h)

theorem retained_le :
    retained v g (price v g) i L ≤ I v g i L ∧
    retained v g (price v g) i L ≤ cap (price v g) L * balanceProb v g (price v g) i L := by
  constructor
  · refine hasSum_le (fun _ => sum_le_sum fun h _ =>
      mul_le_mul_of_nonneg_left (kept_bounds _ _ h).2 (mass_nonneg hv.le hg h))
      (kept_sum hv.le hg _ _ _) (energy_sum hv.le hg _ _)
  refine hasSum_le (fun n => ?_) (kept_sum hv.le hg _ _ _) ((chosen_sum hv.le hg _ _ _).mul_left _)
  rw [block,block,mul_sum]
  refine sum_le_sum fun h _ => ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (kept_le hl (price_pos hv hg).le i h) (mass_nonneg hv.le hg h)

theorem retained_lower :
    I v g i L ≤ retained v g (price v g) i L + cap (price v g) L * total v g i L +
      (cap (price v g) L + (L:ℝ)^3) * payment v g L := by
  refine hasSum_le (fun n => ?_) (energy_sum hv.le hg i L)
    (((kept_sum hv.le hg _ i L).add ((gross_sum hv.le hg i L).mul_left _)).add
      ((debt_hasSum v g L).mul_left _))
  simp only [block,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun h _ => ?_
  rw [mul_left_comm (cap _ _),mul_left_comm (cap _ _ + _),← mul_add,← mul_add]
  by_cases hh : mass v g h = 0
  · simp [hh]
  exact mul_le_mul_of_nonneg_left (energy_split hl hv hg hh i) (mass_nonneg hv.le hg h)

theorem loose_upper :
    I v g i L ≤ cap (price v g) L + (L:ℝ)^3 * payment v g L := by
  refine hasSum_le (fun n => ?_) (energy_sum hv.le hg i L)
    (show HasSum _ (cap (price v g) L + (L:ℝ)^3 * payment v g L) from by
      simpa only [one_mul] using ((mass_sum hv.le hg L).mul_right (cap (price v g) L)).add
        ((debt_hasSum v g L).mul_left ((L:ℝ)^3)))
  simp only [block,mul_sum,sum_mul,← sum_add_distrib]
  refine sum_le_sum fun h _ => ?_
  rw [mul_left_comm ((L:ℝ)^3),← mul_add]
  by_cases hh : mass v g h = 0
  · simp [hh]
  exact mul_le_mul_of_nonneg_left (energy_le hl hv hg hh i) (mass_nonneg hv.le hg h)

end Kernel
end Sweep
