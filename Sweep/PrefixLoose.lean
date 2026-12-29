module

public import Sweep.EarlyMean

/-! # Removing all marks except the start when dominating a contact prefix -/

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


def singleStart (f : Perm α) (n : ℕ) (x : α) := Mott.Marks.start f {x} n x

omit [Fintype α] in
theorem reach_single (hx : x ∈ P) (h : Reach f P x k) : Reach f {x} x k :=
  fun j hj hj' ht => h j hj hj' ((singleton_subset_iff.mpr hx) ht)

theorem single_transfer (hx : x ∈ P) (hz : z ∈ Mott.Marks.start f P n x) (q : α → ℝ) :
    z ∈ singleStart f n x ∧ signal f P q z = signal f {x} q z := by
  obtain ⟨j,hj,hr,rfl⟩ := start_mem.mp hz
  have ht := reach_single hx hr
  exact ⟨start_mem.mpr ⟨j,hj,ht,rfl⟩,(path_signal hx hr q).trans
    (path_signal (mem_singleton_self x) ht q).symm⟩

def firstBill (P : Finset α) (q : α → ℝ) (n : ℕ) (x y : α) (c : Toss ι) :=
  ∑ z, flag (encounter D P n x y z c) * signal (D.run c) P q z ^ 2

def looseBill (f : Perm α) (q : α → ℝ) (n : ℕ) (x y : α) :=
  ∑ z, flag (z ∈ singleStart f n x ∧ mate D z ∈ singleStart f n y) * signal f {x} q z ^ 2

omit [Fintype ι] in
theorem looseBill_pos (f : Perm α) (q : α → ℝ) (n : ℕ) (x y : α) :
    0 ≤ looseBill D f q n x y := sum_nonneg fun _ _ => mul_nonneg (flag_nonneg _) (sq_nonneg _)

omit [Fintype ι] in
theorem first_le (hx : x ∈ P) (hy : y ∈ P) (q : α → ℝ) (n : ℕ) (c : Toss ι) :
    firstBill D P q n x y c ≤ looseBill D (D.run c) q n x y := by
  refine sum_le_sum fun z _ => ?_
  by_cases h : encounter D P n x y z c
  · obtain ⟨ht,he⟩ := single_transfer hx h.1 q
    rw [flag_one h,flag_one (And.intro ht (single_transfer hy h.2 q).1),he]
  rw [flag_zero h,zero_mul]
  exact mul_nonneg (flag_nonneg _) (sq_nonneg _)

omit [Fintype ι] in
theorem two_bills (hb : D.Built) (P : Finset α) (q : α → ℝ) (n : ℕ) (x y : α) (c : Toss ι) :
    jointSignal D P q n x y c = firstBill D P q n x y c + firstBill D P q n y x c := by
  simp only [jointSignal,signalCost,mul_add,sum_add_distrib]
  refine congrArg (firstBill D P q n x y c + ·) ?_
  unfold firstBill
  conv_rhs => rw [← Equiv.sum_comp (mate D)]
  refine sum_congr rfl fun z _ => ?_
  have he : encounter D P n x y z c ↔ encounter D P n y x (mate D z) c := by
    rw [encounter,encounter,mate_twice D hb,and_comm]
  rw [propext he]

end Mott.Wind.Resolvent
