module

public import Sweep.SprayMiss
public import Mott.StationaryTest

/-! # Energy estimate for a probe field on a closed directed cycle -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott
set_option synthInstance.maxSize 512

variable {α : Type} [Fintype α] [DecidableEq α]

namespace Spray
variable {P Q R B : Finset α} {f : Perm α} {i x : α}

variable (D : Spray α) (f : Perm α) (R B : Finset α) (A : Finset α)
  (x : α) (ha : ∀ i, i ∈ A ↔ f.SameCycle i x)

def score (i : α) := D.p i * signAt R B i * D.beam f R B i

include ha

omit [DecidableEq α] in
theorem around (G : α → ℝ) :
    ∑ i ∈ A, G (f.symm i) = ∑ i ∈ A, G i := by
  have he : ∀ i, f.symm i ∈ A ↔ i ∈ A := by
    intro i
    rw [ha,ha,Perm.sameCycle_symm_apply_left]
  rw [← filter_mem_eq_inter (s := univ) (t := A) |>.trans (univ_inter _),sum_filter,sum_filter]
  exact Fintype.sum_equiv f.symm _ _ fun i => by simp only [he]

theorem balance :
    (∑ i ∈ A, D.p i * D.beam f R B (f.symm i)) =
      (∑ i ∈ A, D.p i * signAt R B i) * D.reach f x := by
  have h (i) (hi : i ∈ A) :
      D.beam f R B i - D.beam f R B (f.symm i) +
        D.p i * D.beam f R B (f.symm i) =
          D.p i * signAt R B i * D.reach f x := by
    rw [← D.reach_eq ((ha i).mp hi),← D.equation]; ring
  have he := sum_congr rfl h
  rwa [sum_add_distrib,sum_sub_distrib,around f A x ha,sub_self,zero_add,← sum_mul] at he

theorem power :
    ∑ i ∈ A, D.p i * D.beam f R B (f.symm i)^2 ≤
      2 * D.reach f x * ∑ i ∈ A, D.score f R B i := by
  have h (i) (hi : i ∈ A) :
      D.beam f R B i ^ 2 - D.beam f R B (f.symm i) ^ 2 +
        D.p i * D.beam f R B (f.symm i) ^ 2 ≤ 2 * D.reach f x * D.score f R B i := by
    have he := D.equation f R B i
    rw [D.reach_eq ((ha i).mp hi)] at he
    have hp := mul_nonneg (D.bounds i).1 (sq_nonneg (D.beam f R B i))
    have hq := mul_nonneg (sub_nonneg.mpr (D.bounds i).2)
      (sq_nonneg (D.beam f R B i - D.beam f R B (f.symm i)))
    unfold score
    linarith only [congrArg (fun z : ℝ => z * D.beam f R B i) he,hp,hq]
  have he := sum_le_sum h
  rwa [sum_add_distrib,sum_sub_distrib,around f A x ha (fun i => D.beam f R B i ^ 2),
    sub_self,zero_add,← mul_sum] at he

end Spray
end Mott
