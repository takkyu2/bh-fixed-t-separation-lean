module

public import Sweep.LegError
public import Sweep.LegSeries

/-! # A box-independent estimate on the discrepancy from the common winding -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep

variable {L n : ℕ} {v g : ℝ}

namespace Kernel

variable {b c C : ℝ} {i k : Label L} {σ τ : Perm L}

variable {R : ℝ} {m : ℕ}

theorem expect_step (hv : 0 ≤ v) (hg : 0 < g) (hR : 0 < R) (hL : 2 * R < L)
    (hm : 2 * R * (m:ℝ) ≤ L) (i : Axis) :
    (L:ℝ)^2 * I v g i L ≤
      (2 * (L:ℝ)^2) * total v g i L +
      (40 * ((L^3:ℕ):ℝ) * Real.exp (-R)) * (∑ j : Label L, legCost v g j) -
      (R^2 * ((L^3:ℕ):ℝ)^2) * observedBias v g m (boundedLeg R i (L := L)) := by
  refine hasSum_le (fun n => ?_) ((energy_sum hv hg.le i L).mul_left _)
    ((((gross_sum hv hg.le i L).mul_left _).add ((legBill_sum v g L).mul_left _)).sub
      ((bias_series v hg _ _).mul_left _))
  simp only [block,mul_sum,← sum_add_distrib,← sum_sub_distrib]
  refine sum_le_sum fun h _ => ?_
  by_cases hh : mass v g h = 0
  · simp [hh]
  convert mul_le_mul_of_nonneg_left (leg_error_bound hv hg.le hh hR hL hm i)
    (mass_nonneg hv hg.le h) using 1 <;> ring

theorem scaled_bound (hv : 0 ≤ v) (hg : 0 < g) (hR : 0 < R) (hL : 2 * R < L)
    (hm : 2 * R * (m:ℝ) ≤ L) (i : Axis) :
    I v g i L / (L:ℝ)^4 ≤
      2 * total v g i L / (L:ℝ)^4 - R^2 * observedBias v g m (boundedLeg R i (L := L)) +
      80 * Real.exp (price v g) * Real.exp (-R) := by
  have hl : 0 < (L:ℝ) := by linarith
  have he := (expect_step hv hg hR hL hm i).trans (sub_le_sub
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (legBill_le hv hg.le L) (by positivity))) le_rfl)
  simp only [Nat.cast_pow] at he
  apply (mul_le_mul_iff_right₀ (show 0 < (L:ℝ)^6 by positivity)).mp
  convert he using 1 <;> field_simp
  ring

end Kernel
end Sweep
