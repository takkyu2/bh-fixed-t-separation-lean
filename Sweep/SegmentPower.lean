module

public import Sweep.SegmentFlux

/-! # Control of the maximal excursion by the same color response -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Spray
set_option synthInstance.maxSize 512

variable {α : Type} {f g : Perm α} {x y : α} {I J : Finset α} {w : α → ℝ} {v : ℝ}


variable [Fintype α] [DecidableEq α]
variable (D : Spray α) (f : Perm α) (R B : Finset α)

theorem total_power :
    (∑ i, D.p i * D.beam f R B (f.symm i)^2) ≤
      2 * D.law.eval (D.flow f R B) := by
  let A (j : Finset α) := univ.filter fun i => group f i = j
  have hu (j : Finset α) :
      (∑ i ∈ A j, D.p i * D.beam f R B (f.symm i)^2) ≤
        2 * ∑ i ∈ A j, D.score f R B i := by
    rcases eq_empty_or_nonempty (A j) with he|⟨x,hx⟩
    · simp [he]
    have ha (i) : i ∈ A j ↔ f.SameCycle i x := by
      simp only [A,mem_filter,mem_univ,true_and,← group_eq,(mem_filter.mp hx).2]
    exact (D.power f R B (A j) x ha).trans (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right zero_le_two (D.unit _ _).2) (D.score_nonneg f R B (A j) x ha))
  have hs (F : α → ℝ) : (∑ j, ∑ i ∈ A j, F i) = ∑ i, F i :=
    sum_fiberwise_of_maps_to (s := univ) (t := (univ : Finset (Finset α)))
      (fun i _ => mem_univ (group f i)) F
  have he := sum_le_sum (s := univ) fun j _ => hu j
  rwa [← mul_sum,hs,hs,← mean_flow] at he

theorem flow_pos : 0 ≤ D.law.eval (D.flow f R B) := by
  have hh := (sum_nonneg fun i _ => mul_nonneg (D.bounds i).1 (sq_nonneg _)).trans
    (D.total_power f R B)
  linarith only [hh]

theorem segment_power (hs : Segment f I) :
    (∑ i ∈ I, D.p i * signAt R B i)^2 ≤
      4 * (∑ i, D.p i) * D.law.eval (D.flow f R B) + 18 := by
  let X := ∑ i, D.p i
  let S := D.law.eval (D.flow f R B)
  have hx : 0 ≤ X := sum_nonneg fun i _ => (D.bounds i).1
  have hv : 0 ≤ S := D.flow_pos f R B
  rcases eq_empty_or_nonempty I with he|⟨x,hx'⟩
  · rw [he,sum_empty]
    change (0:ℝ)^2 ≤ 4*X*S+18
    rw [zero_pow (by decide : 2 ≠ 0)]
    positivity
  have hc : (∑ i ∈ I, D.p i * D.beam f R B (f.symm i))^2 ≤
      (∑ i ∈ I, D.p i) * ∑ i ∈ I, D.p i * D.beam f R B (f.symm i)^2 :=
    sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun i _ => (D.bounds i).1)
      (fun i _ => mul_nonneg (D.bounds i).1 (sq_nonneg _))
      (fun _ _ => le_of_eq (by ring))
  have he : (∑ i ∈ I, D.p i * D.beam f R B (f.symm i))^2 ≤ X * (2*S) :=
    hc.trans (mul_le_mul
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => (D.bounds i).1)
      ((sum_le_sum_of_subset_of_nonneg (subset_univ _)
        fun i _ _ => mul_nonneg (D.bounds i).1 (sq_nonneg _)).trans (D.total_power f R B))
      (sum_nonneg fun i _ => mul_nonneg (D.bounds i).1 (sq_nonneg _)) hx)
  have hd := pow_le_pow_left₀ (abs_nonneg _) (D.segment_balance f R B hs hx') 2
  rw [sq_abs] at hd
  unfold X S at he
  linarith only [he,hd,sq_nonneg ((∑ i ∈ I, D.p i * signAt R B i) -
    2 * ∑ i ∈ I, D.p i * D.beam f R B (f.symm i))]

end Mott.Spray
