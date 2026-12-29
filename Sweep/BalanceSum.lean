module

public import Sweep.BalanceBill

/-! # Summability for cancellation observables and the exponential remainder -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep

variable {L n : ℕ} {v g : ℝ}

namespace Kernel


variable {i : Axis} {h : History L n} {A : Finset (Label L)} {d : ℝ}

def payment (v g : ℝ) (L : ℕ) :=
  2 * Real.exp (-(L:ℝ)) * ∑ j : Label L, boundTag v g j

theorem payment_le (L : ℕ) (hv : 0 ≤ v) (hg : 0 ≤ g) :
    payment v g L ≤ 2 * Real.exp (-(L:ℝ)) * ((L:ℝ)^3 * (L^3 + 1)) := by
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (sum_le_sum fun j _ => boundTag_le j hv hg).trans_eq ?_
  simp [Label,mul_add]

theorem debt_hasSum (v g : ℝ) (L : ℕ) :
    HasSum (block v g (L := L) (fun _ => debt v g)) (payment v g L) := by
  have ht := (hasSum_sum (s := (univ : Finset (Label L)))
    (fun j _ => marked_series v g j)).mul_left (2 * Real.exp (-(L:ℝ)))
  unfold payment
  convert ht using 1
  funext n
  simp only [block,debt,tagBill,mul_sum]
  rw [sum_comm (s := (univ : Finset (Label L)))]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem weight_energy (i : Axis) (h : History L n) : |energy i h| ≤ 4^n :=
  (Mott.Wind.pointwise i h).1

theorem short_bounds (d : ℝ) (i : Axis) (h : History L n) :
    0 ≤ shortPart d i h ∧ shortPart d i h ≤ energy i h :=
  ⟨sum_nonneg fun _ _ => by split <;> positivity,
    sum_le_sum fun _ _ => by split <;> simp [sq_nonneg]⟩

theorem kept_bounds (d : ℝ) (i : Axis) (h : History L n) :
    0 ≤ kept d i h ∧ kept d i h ≤ energy i h := by
  unfold kept
  split <;> simp [energy_nn]

section
variable (hv : 0 ≤ v) (hg : 0 ≤ g) (d : ℝ) (i : Axis) (L : ℕ)
include hv hg

theorem short_sum : HasSum (block v g (L := L) (fun _ => shortPart d i)) (shortI v g d i L) := by
  refine (block_summable hv hg _ fun n h => ?_).hasSum
  obtain ⟨hp,hb⟩ := short_bounds d i h
  rw [abs_of_nonneg hp]
  exact hb.trans ((le_abs_self _).trans (weight_energy i h))

theorem kept_sum : HasSum (block v g (L := L) (fun _ => kept d i)) (retained v g d i L) := by
  refine (block_summable hv hg _ fun n h => ?_).hasSum
  obtain ⟨hp,hb⟩ := kept_bounds d i h
  rw [abs_of_nonneg hp]
  exact hb.trans ((le_abs_self _).trans (weight_energy i h))

theorem chosen_sum : HasSum (block v g (L := L) (fun _ => chosen d i)) (balanceProb v g d i L) := by
  refine (block_summable hv hg _ fun n h => ?_).hasSum
  unfold chosen
  split
  · rw [abs_one]; exact one_le_pow₀ (by norm_num)
  rw [abs_zero]; positivity

theorem energy_sum : HasSum (block v g (L := L) (fun _ => energy i)) (I v g i L) :=
  (block_summable hv hg _ fun _ h => weight_energy i h).hasSum

theorem gross_sum : HasSum (block v g (L := L) (fun _ h => (W h.2.2 i:ℝ)^2)) (total v g i L) :=
  (block_summable hv hg _ fun n h => by
    rw [abs_of_nonneg (sq_nonneg _),← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) (abs_wind _ _) 2).trans (Mott.index_four n).2).hasSum

end

end Kernel
end Sweep
