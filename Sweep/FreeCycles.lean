module

public import Sweep.FreeSeam

/-! # Physical cycle-count identities for the ideal gas -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep

variable {L n : ℕ} {v g : ℝ}

namespace Bose

variable {X : Type} [Fintype X] {w : X → ℝ} {m j : ℕ}


def select (w : X → ℝ) (n : ℕ) (f : ℕ → ℝ) :=
  ∑ j ∈ range n, (q w j + 1) * f (j+1) * ratio w n j

theorem number_orbit (σ : Perm L) (l : Label L) : number σ l = (orbit σ l).card := by
  simp [number,orbit]

theorem cycle_formula (hL : 0 < L) (v : ℝ) (f : ℕ → ℝ) :
    (∑ σ : Perm L, law v 0 σ * ∑ l, f (orbit σ l).card) =
    select (mode (L := L) v) (L^3) f := by
  have ht := label_test (mode (L := L) v) (L^3) (fun j _ => f j)
  simp only [number_orbit,← sum_mul] at ht
  simp only [law_modes hL,div_mul_eq_mul_div,← sum_div]
  rw [ht]
  simp only [select,q,powers,sub_add_cancel,ratio,← mul_div_assoc,sum_div]

def couple (w : X → ℝ) (n : ℕ) := select w n (fun j => ((j-1:ℕ):ℝ))

def massAbove (w : X → ℝ) (n k : ℕ) := select w n (fun j => if k < j then 1 else 0)

theorem free_pair (hL : 0 < L) (v : ℝ) :
    P₂ v 0 L = couple (mode (L := L) v) (L^3) /
      ((L^3:ℕ) * (((L^3:ℕ):ℝ)-1)) := by
  have ho (σ : Perm L) (i : Label L) : i ∈ orbit σ i :=
    mem_filter.mpr ⟨mem_univ _,Equiv.Perm.SameCycle.rfl⟩
  rw [couple,← cycle_formula hL]
  simp only [P₂,pair,card_erase_of_mem (ho _ _),← mul_div_assoc,← sum_div]

theorem free_tail (hL : 0 < L) (v : ℝ) (k : ℕ) :
    tail v 0 k L = massAbove (mode (L := L) v) (L^3) k / ((L^3:ℕ):ℝ) := by
  rw [massAbove,← cycle_formula hL]
  simp only [tail,fraction,← mul_div_assoc,← sum_div]

theorem couple_bounds (hw : ∀ j, 0 ≤ q w j) (n : ℕ) :
    groundPairs w n ≤ couple w n ∧ couple w n ≤ groundPairs w n + spreadCount w n := by
  simp only [groundPairs,couple,select,spreadCount,← sum_add_distrib,Nat.add_sub_cancel]
  refine ⟨sum_le_sum fun j _ => ?_,sum_le_sum fun j _ => ?_⟩
  · exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (by positivity)
      (le_add_of_nonneg_left (hw j))) (ratio_bounds hw n j).1
  rw [add_mul,one_mul,add_mul,add_comm]
  apply add_le_add_right
  exact (mul_le_of_le_one_right (mul_nonneg (hw j) (by positivity))
    (ratio_bounds hw n j).2).trans (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (Nat.le_succ j)) (hw j))

theorem above_bounds (hw : ∀ j, 0 ≤ q w j) (n k : ℕ) :
    primary w n - k ≤ massAbove w n k ∧
    massAbove w n k ≤ primary w n + ∑ j ∈ range n, if k ≤ j then q w j else 0 := by
  simp only [massAbove,select,primary]
  constructor
  · rw [sub_le_iff_le_add]
    have hi : (∑ j ∈ range n, if j < k then (1:ℝ) else 0) ≤ k := by
      rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
      exact Nat.cast_le.mpr ((card_le_card (show _ ⊆ range k from fun j hj =>
        mem_range.mpr (mem_filter.mp hj).2)).trans_eq (card_range _))
    refine le_trans ?_ (add_le_add_right hi _)
    rw [← sum_add_distrib]
    refine sum_le_sum fun j _ => ?_
    by_cases h : k < j+1
    · simp only [h,↓reduceIte,mul_one]
      exact (le_mul_of_one_le_left (ratio_bounds hw n j).1 (le_add_of_nonneg_left
        (hw j))).trans (le_add_of_nonneg_right (by split <;> norm_num))
    simp [h,show j < k by omega,(ratio_bounds hw n j).2]
  rw [← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  by_cases h : k < j+1
  · simp only [h,show k ≤ j by omega,↓reduceIte,mul_one,add_mul,one_mul]
    rw [add_comm]
    exact add_le_add_right (mul_le_of_le_one_right (hw j) (ratio_bounds hw n j).2) _
  simp [h,show ¬ k ≤ j by omega,(ratio_bounds hw n j).1]

end Bose
end Sweep
