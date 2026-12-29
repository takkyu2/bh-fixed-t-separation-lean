module

public import Sweep.ThinPlan

/-! # The fixed involution exchanging the two inputs of every switch -/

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




def mate : Perm α :=
  let c : Toss ι := fun _ => false
  (D.run c).symm * D.run (complement D univ c)

omit [Fintype ι] in
theorem mate_pair (hb : D.Built) (i : ι) :
    mate D (D.left i) = D.right i ∧ mate D (D.right i) = D.left i := by
  obtain ⟨a,b⟩ := complement_pair D hb (fun _ => false) (mem_univ (D.left i))
    (mem_univ (D.right i))
  simp only [mate,Perm.mul_apply,a,b,symm_apply_apply,and_self]

omit [Fintype ι] in
theorem mate_single (hb : D.Built) (h : singleAt D univ z) : mate D z = z := by
  simp only [mate,Perm.mul_apply,complement_single D hb _ h,symm_apply_apply]

omit [Fintype ι] in
theorem mate_twice (hb : D.Built) (z : α) : mate D (mate D z) = z := by
  rcases split_at D univ z with h|⟨i,_,_,h⟩
  · rw [mate_single D hb h,mate_single D hb h]
  obtain ⟨a,b⟩ := mate_pair D hb i
  rcases h with rfl|rfl <;> simp only [a,b]

def meets (A : Finset α) (z : α) := flag (mate D z ∈ A)

def bridges (A B : Finset α) := flow (meets D A) B

omit [Fintype ι] in
theorem bridges_card (A B : Finset α) :
    bridges D A B = (#(B.filter (fun z => mate D z ∈ A)) : ℝ) := by
  rw [← show (∑ _ ∈ B.filter (fun z => mate D z ∈ A), (1:ℝ)) =
    (#(B.filter (fun z => mate D z ∈ A)):ℝ) by simp, sum_filter]
  refine sum_congr rfl fun z _ => ?_
  by_cases hz : mate D z ∈ A <;> simp [meets,flag,hz]

omit [Fintype ι] in
theorem bridges_swap (hb : D.Built) (A B : Finset α) :
    bridges D A B = bridges D B A := by
  rw [bridges_card,bridges_card]
  congr 1
  exact card_bij' (fun z _ => mate D z) (fun z _ => mate D z)
    (fun z hz => mem_filter.mpr ⟨(mem_filter.mp hz).2,by
      rw [mate_twice D hb]; exact (mem_filter.mp hz).1⟩)
    (fun z hz => mem_filter.mpr ⟨(mem_filter.mp hz).2,by
      rw [mate_twice D hb]; exact (mem_filter.mp hz).1⟩)
    (fun z _ => mate_twice D hb z) (fun z _ => mate_twice D hb z)

omit [Fintype ι] in
theorem bridges_nonneg (A B : Finset α) : 0 ≤ bridges D A B := by
  rw [bridges_card]; positivity

omit [Fintype ι] in
theorem bridges_le (A B : Finset α) : bridges D A B ≤ (#B:ℝ) := by
  rw [bridges_card]
  exact_mod_cast card_filter_le _ _

omit [Fintype ι] in
theorem meets_square (hb : D.Built) (A C : Finset α) :
    ∑ z ∈ C, meets D A z ^ 2 ≤ (#A:ℝ) := by
  have h (z : α) : meets D A z ^ 2 = meets D A z := by
    by_cases ht : mate D z ∈ A <;> simp [meets,flag,ht]
  simp_rw [h]
  exact (bridges_swap D hb A C).trans_le (bridges_le D _ _)

end Mott.Wind.Resolvent
