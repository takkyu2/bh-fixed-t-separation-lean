module

public import Sweep.ShiftNormal
public import Sweep.BondBill

/-! # The exact Bernoulli void probability and a uniform bound for missed long loops -/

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


open Spray
variable (S : Spray α) {η : ℝ}

theorem void_law (hs : ∀ x, S.p x = η) (A : Finset α) :
    S.law.event (fun y => Disjoint A (marks y)) = (1-η)^#A := by
  induction A using Finset.induction_on with
  | empty => simp [Weighted.event_flag,flag,Weighted.eval_const]
  | @insert x A hx ih =>
    rw [card_insert_of_notMem hx,pow_succ',← ih,Weighted.event_flag,Weighted.event_flag,
      ← Weighted.eval_mul,← S.resample x]
    refine S.law.eval_congr fun y _ => ?_
    have ht : ¬Disjoint (insert x A) (marks (setBit x true y)) := by
      intro h; exact disjoint_left.mp h (mem_insert_self _ _) (by simp [setBit])
    have hf : Disjoint (insert x A) (marks (setBit x false y)) ↔ Disjoint A (marks y) := by
      rw [disjoint_left,disjoint_left]
      refine ⟨fun h z hz hy => h (mem_insert_of_mem hz) ?_,fun h z hz hy => ?_⟩
      · have hne : z ≠ x := by rintro rfl; contradiction
        simpa [setBit,hne] using hy
      rcases mem_insert.mp hz with rfl|hz
      · simp [setBit] at hy
      have hne : z ≠ x := by rintro rfl; contradiction
      exact h hz (by simpa [setBit,hne] using hy)
    simp only [both,hs,flag_zero ht,mul_zero,zero_add,hf]

theorem void_tail (hs : ∀ x, S.p x = η) (he : 0 < η) (hu : η ≤ 1)
    (f : Perm α) (x : α) (F : ℕ) :
    S.law.event (fun y => x ∉ mesh f (marks y) ∧ F < #(loop f x)) ≤ Real.exp (-η*F) := by
  by_cases h : F < #(loop f x)
  · refine le_trans (S.law.event_mono (B := fun y => Disjoint (loop f x) (marks y)) ?_) ?_
    · exact fun y _ hy => disjoint_left.mpr fun z hz hyz =>
        hy.1 (mem_mesh.mpr ⟨z,hyz,(mem_loop.mp hz).symm⟩)
    rw [void_law S hs]
    have h₁ : 1 - η ≤ Real.exp (-η) := by linarith only [Real.add_one_le_exp (-η)]
    refine (pow_le_pow_left₀ (sub_nonneg.mpr hu) h₁ _).trans ?_
    rw [← Real.exp_nat_mul,Real.exp_le_exp,mul_comm]
    exact mul_le_mul_of_nonpos_left (by exact_mod_cast h.le) (by linarith)
  simp [h,Weighted.event_flag,flag,Weighted.eval_const,(Real.exp_pos _).le]

omit [Fintype ι] in
theorem no_long_miss (hs : ∀ x, S.p x = η) (he : 0 < η) (hu : η ≤ 1)
    (c : Toss ι) (F : ℕ) :
    S.law.event (fun y => ¬briefAt D (mesh (D.run c) (marks y)) c F) ≤
      Fintype.card α * Real.exp (-η*F) := by
  refine (S.law.event_union univ (fun x y =>
    x ∉ mesh (D.run c) (marks y) ∧ F < #(loop (D.run c) x)) ?_).trans ?_
  · intro y _ hy
    unfold briefAt at hy
    push Not at hy
    obtain ⟨x,hx,hi⟩ := hy
    exact ⟨x,mem_univ _,hx,hi⟩
  simpa only [sum_const,card_univ,nsmul_eq_mul] using
    sum_le_sum (s := univ) fun x _ => void_tail S hs he hu (D.run c) x F

end Mott.Wind.Resolvent
