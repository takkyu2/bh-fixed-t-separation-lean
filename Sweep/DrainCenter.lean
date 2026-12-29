module

public import Sweep.DrainWire

/-! # Centering on the large component and retaining zero current elsewhere -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Wind.Resolvent
set_option synthInstance.maxSize 512

variable {α : Type} [Fintype α] {f g : Perm α} {x y z a b : α}
  {B P C : Finset α} {q d : α → ℝ}

variable {ι : Type} [Fintype ι] [DecidableEq ι] (D : Switches ι α)
  {i : ι} {c : Toss ι}


variable {d : Toss ι} {U : Finset α}

open Sweep.Chain
variable {L Q m : ℕ} [NeZero L] {s : α → Site L} {u : α → ℝ}


def averageOn (q : α → ℝ) (C : Finset α) := flow q C / #C

def drain (q : α → ℝ) (C : Finset α) (z : α) :=
  if z ∈ C then q z - averageOn q C else 0

omit [Fintype α] in
theorem average_total (q : α → ℝ) (C : Finset α) : #C * averageOn q C = flow q C := by
  rcases C.eq_empty_or_nonempty with h | h
  · simp [h,flow]
  exact mul_div_cancel₀ _ (by exact_mod_cast h.card_pos.ne')

omit [Fintype α] in
theorem average_zero (q : α → ℝ) (C : Finset α) :
    ∑ z ∈ C, (q z - averageOn q C) = 0 := by
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,average_total]
  exact sub_self _

omit [Fintype α] in
theorem drain_square (h : C ⊆ B) (q : α → ℝ) :
    ∑ z ∈ B, drain q C z ^ 2 ≤ ∑ z ∈ C, q z ^ 2 := by
  have he (z) (hz : z ∈ C) :
      drain q C z ^ 2 = q z ^ 2 - 2 * averageOn q C * q z + averageOn q C ^ 2 := by
    rw [drain,ite_eq_left hz]; ring
  rw [← sum_subset h (f := fun z => drain q C z ^ 2) (by
    intro z _ hz; simp [drain,hz]),sum_congr rfl he,sum_add_distrib,sum_sub_distrib,
    ← mul_sum,sum_const,nsmul_eq_mul]
  have ht := congrArg (fun x : ℝ => x * averageOn q C) (average_total q C)
  unfold flow at ht
  linarith only [ht,mul_nonneg (Nat.cast_nonneg (α := ℝ) #C) (sq_nonneg (averageOn q C))]

omit [Fintype α] in
theorem drain_pair (h : C ⊆ B) (q u : α → ℝ) :
    (∑ z ∈ B, drain q C z * u z) =
    ∑ z : C, datum C q z * (u z - averageOn u C) := by
  rw [← sum_subset h (f := fun z => drain q C z * u z) (by
    intro z _ hz; simp [drain,hz])]
  have he (z) (hz : z ∈ C) : drain q C z * u z = q z * u z - averageOn q C * u z := by
    rw [drain,ite_eq_left hz,sub_mul]
  rw [show (∑ z : C, datum C q z * (u z - averageOn u C)) =
      ∑ z ∈ C, q z * (u z - averageOn u C) from sum_attach C (fun z => q z * (u z - averageOn u C)),
    sum_congr rfl he,sum_sub_distrib,← mul_sum]
  simp only [mul_sub,sum_sub_distrib,← sum_mul,averageOn,flow]
  ring

omit [Fintype α] in
theorem pin_dirichlet (h : P ⊆ B) (hs : C ⊆ B) (f : Perm α) (u : α → ℝ) :
    ∑ z ∈ C, (u z - u (f z))^2 ≤ 2 * diff f B P u := by
  refine (sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => sq_nonneg _).trans ?_
  have hh : B.filter (· ∈ P) = P := by simp [filter_mem_eq_inter,inter_eq_right.mpr h]
  have hv : (∑ z ∈ P, u z ^ 2) = ∑ z ∈ B, if z ∈ P then u z ^ 2 else 0 := by
    rw [← sum_filter,hh]
  rw [diff,hv,← sum_add_distrib,mul_sum]
  refine sum_le_sum fun z _ => ?_
  by_cases hz : z ∈ P <;> simp only [grad,cut,hz,ite_true,ite_false] <;>
    linarith only [sq_nonneg (u (f z) + u z),sq_nonneg (u (f z) - u z)]

end Mott.Wind.Resolvent
