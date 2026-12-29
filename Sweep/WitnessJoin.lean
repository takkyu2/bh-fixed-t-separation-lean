module

public import Sweep.WitnessWide

/-! # The exceptional child has coefficient arbitrarily close to one -/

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




theorem fragment_loop (hB : B ∈ fragments f P) (hx : x ∈ B) (hy : y ∈ B) :
    y ∈ loop f x := by
  obtain ⟨u,v,rfl,_⟩ := fragment_pair hB
  exact mem_loop.mpr ((mem_shard.mp hx).same.symm.trans (mem_shard.mp hy).same)

omit [Fintype α] in
theorem charge_split {p : α → Prop} {J : ℝ} (hj : 1 ≤ J) (hk : #B ≤ k)
    (hu : ∀ x ∈ B, ¬p x → q x ≠ 0 → ∀ y ∈ B, ¬p y → x = y) :
    (∑ x ∈ B, q x)^2 ≤ ∑ x ∈ B, ((1+1/J)*q x^2 + markLoss J k*(flag (p x)*q x^2)) := by
  let H := B.filter p
  let T := B.filter fun x => ¬p x
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  have he : (∑ x ∈ B, flag (p x)*q x^2) = ∑ x ∈ H, q x^2 := by
    simp only [H,sum_filter,flag,ite_mul,one_mul,zero_mul]
  have hh : (∑ x ∈ B, q x) = (∑ x ∈ T, q x) + ∑ x ∈ H, q x :=
    (add_comm _ _).trans (sum_filter_add_sum_filter_not B p q) |>.symm
  rw [he,hh]
  refine mark_join hj k _ _ _ _ (sq_sum_le_card_mul_sum_sq.trans ?_) ?_
    (sum_nonneg fun _ _ => sq_nonneg _)
  · have hl : #H ≤ k^2 :=
      ((card_filter_le _ _).trans hk).trans (Nat.le_self_pow (by decide) _)
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hl) (sum_nonneg fun _ _ => sq_nonneg _)
  refine le_trans ?_ (le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _))
  by_cases hv : ∃ x ∈ T, q x ≠ 0
  · obtain ⟨x,hx,hn⟩ := hv
    obtain ⟨hx',hp⟩ := mem_filter.mp hx
    rw [sum_eq_single_of_mem x hx (fun y hy hne => False.elim <| hne
      (hu x hx' hp hn y (mem_filter.mp hy).1 (mem_filter.mp hy).2).symm)]
    exact single_le_sum (fun _ _ => sq_nonneg _) hx'
  push Not at hv
  rw [sum_eq_zero hv,zero_pow (by decide : 2 ≠ 0)]
  exact sum_nonneg fun _ _ => sq_nonneg _

omit [NeZero L] in
theorem wide_join {J : ℝ} (hj : 1 ≤ J) (hw : wide f s t q)
    (hB : B ∈ fragments f P) (hP : P ⊆ U) (hd : ¬Disjoint B U) (hk : #(B ∩ U) ≤ k) :
    flow q B ^ 2 ≤ ∑ x ∈ B ∩ U, ((1+1/J)*flow q (shard f U x)^2 +
        markLoss J k*(flag (reachableFar f U s t x)*flow q (shard f U x)^2)) := by
  rw [fragment_split hB hP hd]
  refine charge_split hj hk ?_
  intro x hx ha he y hy hb
  obtain ⟨a,h₁,h₂⟩ := exists_ne_zero_of_sum_ne_zero he
  exact wide_unique hw (mem_inter.mp hy).2
    (fragment_loop hB (mem_inter.mp hx).1 (mem_inter.mp hy).1) ha hb
    (mem_loop.mpr (mem_shard.mp h₁).same) h₂

end Mott.Wind.Resolvent
