module

public import Sweep.PinSolo

/-! # A lower bound on the chance of a single pin using arbitrary independent rates -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Wind.Resolvent
set_option synthInstance.maxSize 512

variable {α : Type} [Fintype α] {f g : Perm α} {x y z a b : α}
  {B P C : Finset α} {q d : α → ℝ}


open Spray

variable (S : Spray α)

theorem hit_le (f : Perm α) (x : α) :
    S.reach f x ≤ ∑ y ∈ loop f x, S.p y := by
  have he (y : α) : S.law.eval (fun a => flag (y ∈ marks a)) = S.p y := by
    rw [← S.resample y]
    refine (S.law.eval_congr (g := fun _ => S.p y) (fun a _ => ?_)).trans
      (by simp [Weighted.eval_const])
    simp [both,setBit,flag]
  rw [sum_congr rfl (fun y _ => (he y).symm),
    ← Weighted.eval_sum S.law _ (fun y a => flag (y ∈ marks a))]
  apply S.law.eval_mono
  intro a _
  by_cases h : Live f (marks a) x
  · rw [flag_one h]
    obtain ⟨i,hi,ht⟩ := h
    exact (flag_one hi).symm.le.trans (single_le_sum (fun _ _ => flag_nonneg _)
      (mem_loop.mpr ht.symm))
  rw [flag_zero h]
  exact sum_nonneg fun _ _ => flag_nonneg _

def alone (f : Perm α) (C : Finset α) :=
  S.law.eval fun y => ∑ z ∈ C, flag (solo f z y)

theorem alone_nonneg (f : Perm α) (C : Finset α) : 0 ≤ alone S f C :=
  S.law.eval_nonneg fun _ _ => sum_nonneg fun _ _ => flag_nonneg _

theorem alone_le (hC : C ∈ loops f) :
    (∑ x ∈ C, S.p x) * (1 - ∑ x ∈ C, S.p x) ≤ alone S f C := by
  rw [sum_mul,alone,Weighted.eval_sum]
  refine sum_le_sum fun x hx => le_trans ?_ (S.miss_one f x)
  have h := hit_le S f x
  rw [identify hC hx] at h
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left h _) (S.bounds x).1

theorem single_weight (hC : C ∈ loops f) (ha : 1/4 ≤ ∑ x ∈ C, S.p x)
    (hb : ∑ x ∈ C, S.p x ≤ 1/2) : 1/8 ≤ alone S f C := by
  refine le_trans ?_ (alone_le S hC)
  have ht : (0:ℝ) ≤ 1 - ∑ x ∈ C, S.p x := by linarith
  nlinarith only [mul_le_mul_of_nonneg_right ha ht,hb]

def soloSum (f : Perm α) (q : α → ℝ) :=
  ∑ C ∈ loops f, cost q C * alone S f C

theorem soloSum_le (f : Perm α) (q : α → ℝ) :
    soloSum S f q ≤ S.law.eval (fun y => ∑ z ∈ marks y, arc f (marks y) q z ^ 2) := by
  unfold soloSum alone
  simp_rw [← Weighted.eval_mul]
  rw [← Weighted.eval_sum S.law _ (fun C y => cost q C * ∑ z ∈ C, flag (solo f z y))]
  apply S.law.eval_mono
  intro y _
  simp_rw [mul_comm (cost q _)]
  exact solo_bound f y q

end Mott.Wind.Resolvent
