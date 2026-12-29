module

public import Sweep.SpraySquare

/-! # Adding the signed occupations of all circular orbits -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott
set_option synthInstance.maxSize 512

variable {α : Type} [Fintype α] [DecidableEq α]

namespace Spray
variable {P Q R B : Finset α} {f : Perm α} {i x : α}

variable {β : Type} [Fintype β] [DecidableEq β]
variable (D : Spray α) (f : Perm α) (R B : Finset α) (key : α → β)
  (hk : ∀ i j, key i = key j ↔ f.SameCycle i j)

def flow (y : Toss α) :=
  ∑ i, D.p i * signAt R B i * colour f (marks y) R B i

theorem mean_flow :
    D.law.eval (D.flow f R B) = ∑ i, D.score f R B i := by
  unfold flow score beam
  rw [Weighted.eval_sum D.law univ (fun i y =>
    D.p i * signAt R B i * colour f (marks y) R B i)]
  exact sum_congr rfl fun _ _ => D.law.eval_mul _ _

def squares (key : α → β) (w : α → ℝ) :=
  ∑ j, (∑ i with key i = j, w i)^2

include hk

theorem all_cycles :
    squares key (fun i => D.p i * signAt R B i) ≤
      2 * (∑ i, D.p i) * D.law.eval (D.flow f R B) + ∑ i, D.p i := by
  let A (j : β) := univ.filter fun i => key i = j
  have hu (j : β) :
      (∑ i ∈ A j, D.p i * signAt R B i)^2 ≤
        2 * (∑ i, D.p i) * (∑ i ∈ A j, D.score f R B i) + ∑ i ∈ A j, D.p i := by
    rcases eq_empty_or_nonempty (A j) with he|⟨x,hx⟩
    · simp [he]
    have ha (i) : i ∈ A j ↔ f.SameCycle i x := by
      simp only [A,mem_filter,mem_univ,true_and,← hk,(mem_filter.mp hx).2]
    have hv := D.one_cycle f R B (A j) x ha
    have hs : (∑ i ∈ A j, D.p i) ≤ ∑ i, D.p i :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => (D.bounds i).1
    exact hv.trans (add_le_add_left ((mul_le_mul_of_nonneg_right hs
      (mul_nonneg zero_le_two (D.score_nonneg f R B (A j) x ha))).trans_eq (by ring)) _)
  have he := sum_le_sum (s := univ) fun j _ => hu j
  have hs (F : α → ℝ) :
      (∑ j, ∑ i ∈ A j, F i) = ∑ i, F i :=
    sum_fiberwise_of_maps_to (s := univ) (t := (univ : Finset β))
      (fun i _ => mem_univ (key i)) F
  rw [sum_add_distrib,← mul_sum,hs,hs,← mean_flow] at he
  exact he

end Spray
end Mott
