module

public import Sweep.PrefixLoose

/-! # Summing stopped charges over the possible positions of a second pin -/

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

open Sweep.Current Sweep.Bose
variable {q₃ : Axis → α → ℝ} {R δ : ℝ} {j : Axis}

variable {ρ : ℝ} {F : ℕ}

variable {κ : ℝ}

open Spray
variable (S : Spray α) {J N t k n : ℕ} {r η : ℝ}

open TestSet
open Mott.Marks
variable {l : ℕ} {A T V : Finset α}



variable {Λ e δ₀ : ℝ}

variable {γ E : ℝ}


def leadBill (f : Perm α) (q : α → ℝ) (n : ℕ) (x : α) :=
  ∑ k ∈ (range n).filter (Reach f {x} x), pathSum f q x k ^ 2

theorem single_sum (f : Perm α) (q : α → ℝ) (n : ℕ) (x : α) :
    (∑ z ∈ singleStart f n x, signal f {x} q z ^ 2) = leadBill f q n x := by
  have h (k) (hk : k ∈ (range n).filter (Reach f {x} x)) :=
    (mem_filter.mp hk).2
  have hi : Set.InjOn (fun k : ℕ => (f^k) x) ↑((range n).filter (Reach f {x} x)) := by
    intro i hi j hj he
    rcases lt_trichotomy i j with hh|hh|hh
    · exact (reach_distinct (mem_singleton_self _) (h _ hj) hh he).elim
    · exact hh
    exact (reach_distinct (mem_singleton_self _) (h _ hi) hh he.symm).elim
  rw [singleStart,Mott.Marks.start,sum_image hi,leadBill]
  exact sum_congr rfl fun k hk => by rw [path_signal (mem_singleton_self _) (h _ hk)]

theorem single_load (f : Perm α) (n : ℕ) (z : α) :
    ∑ y, flag (z ∈ singleStart f n y) ≤ (n:ℝ) := by
  have hs : univ.filter (fun y => z ∈ singleStart f n y) ⊆
      (range n).image fun k => (f^k).symm z := by
    intro y hy
    obtain ⟨k,hk,_,he⟩ := start_mem.mp (mem_filter.mp hy).2
    exact mem_image.mpr ⟨k,mem_range.mpr hk,(f^k).symm_apply_eq.mpr he.symm⟩
  have hh : #(univ.filter fun y => z ∈ singleStart f n y) ≤ n :=
    (card_le_card hs).trans (card_image_le.trans_eq (card_range n))
  have he := Spray.size (univ.filter fun y => z ∈ singleStart f n y)
  simp only [mem_filter,mem_univ,true_and] at he
  exact he.trans_le (Nat.cast_le.mpr hh)

omit [Fintype ι] in
theorem loose_sum (f : Perm α) (q : α → ℝ) (n : ℕ) (x : α) :
    ∑ y, looseBill D f q n x y ≤ n * leadBill f q n x := by
  unfold looseBill
  rw [sum_comm,← single_sum]
  conv_rhs => rw [← univ_inter (singleStart f n x),← filter_mem_eq_inter,sum_filter,mul_sum]
  refine sum_le_sum fun z _ => ?_
  by_cases hz : z ∈ singleStart f n x
  · simp only [hz,true_and,ite_true,← sum_mul]
    exact mul_le_mul_of_nonneg_right (single_load _ _ _) (sq_nonneg _)
  simp [hz,flag]

end Mott.Wind.Resolvent
