module

public import Sweep.EarlyHit

/-! # An early return with no two nearby marks reads a single short cycle -/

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


theorem loop_walk (hk : 0 < k) (he : (f^k) x = x) :
    loop f x ⊆ (range k).image fun j => (f^j) x := by
  intro y hy
  refine follow (A := fun z => z ∈ (range k).image fun j => (f^j) x)
    (mem_image.mpr ⟨0,mem_range.mpr hk,rfl⟩) (mem_loop.mp hy) ?_
  intro z hz
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
  rw [← Perm.mul_apply,← pow_succ']
  have hh := mem_range.mp hj
  rcases eq_or_lt_of_le (show j+1 ≤ k by omega) with h|h
  · rw [h,he]; exact mem_image.mpr ⟨0,mem_range.mpr hk,rfl⟩
  exact mem_image.mpr ⟨_,mem_range.mpr h,rfl⟩

theorem early_alone {u : Toss α} (hx : x ∈ marks u) (hs : ¬collision f (marks u) n)
    (he : ¬Reach f (marks u) x n) :
    solo f x u ∧ #(loop f x) ≤ n := by
  unfold Reach at he
  push Not at he
  obtain ⟨k,hk,hn,hm⟩ := he
  have ht (j) (hj : j ≤ n) (hz : (f^j) x ∈ marks u) : (f^j) x = x := by
    cases j with
    | zero => rfl
    | succ j =>
      by_contra hh
      exact hs ⟨x,hx,j,by omega,hz,Ne.symm hh⟩
  have hu := loop_walk hk (ht k hn hm)
  refine ⟨⟨hx,fun y hy hl => ?_⟩,
    (card_le_card hu).trans (card_image_le.trans ((card_range _).trans_le hn))⟩
  obtain ⟨i,hi,rfl⟩ := mem_image.mp (hu (mem_loop.mpr hl.symm))
  exact ht _ ((mem_range.mp hi).le.trans hn) hy

def tinyCharge (f : Perm α) (n : ℕ) (q : α → ℝ) (x : α) :=
  flag (#(loop f x) ≤ n) * cost q (loop f x)

theorem early_local (f : Perm α) (n : ℕ) (q : α → ℝ) (u : Toss α) :
    earlyTotal f (marks u) n q ≤
      (∑ x ∈ marks u, tinyCharge f n q x) +
      flag (collision f (marks u) n) * arcPower f (marks u) q := by
  rw [arcPower,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun x hx => ?_
  have hp : 0 ≤ tinyCharge f n q x := mul_nonneg (flag_nonneg _) (cost_nonneg _ _)
  by_cases he : Reach f (marks u) x n
  · rw [earlyPower,flag_zero (not_not.mpr he),zero_mul]
    exact add_nonneg hp (mul_nonneg (flag_nonneg _) (sq_nonneg _))
  rw [earlyPower,flag_one he,one_mul]
  by_cases hh : collision f (marks u) n
  · rw [flag_one hh,one_mul]; exact le_add_of_nonneg_left hp
  obtain ⟨hs,hl⟩ := early_alone hx hh he
  rw [flag_zero hh,zero_mul,add_zero,tinyCharge,flag_one hl,one_mul,solo_arc hs,cost]

end Mott.Wind.Resolvent
