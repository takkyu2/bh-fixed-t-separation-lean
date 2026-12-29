module

public import Sweep.PinCovariance

/-! # One common orbit contributes at most its length times the maximal atomic weight -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Tags
set_option synthInstance.maxSize 512

open Patch Catalogue
variable {R L k n m d K : ℕ} {r t h w β ε b : ℝ}
  {x y : Site L}

variable (P : MeshLaw (L^3) ((n+1)*(m+1)) (cubicRates L r) b (w/((n+1:ℕ):ℝ)))


open Profile
variable {A : Weighted (Site L)} {η z c : ℝ}

def revisit (x y : Site L) (k : ℕ) (q : Tip (Site L) (L^3)) :=
  ∑ i, if (orbit q.2 i).card = k then
    atSite x i (place q.1) * (∑ j ∈ orbit q.2 i, atSite y j (place q.1)) else 0

theorem split_roots (x y : Site L) (k : ℕ) (q : Tip (Site L) (L^3)) :
    chosen k L q x * chosen k L q y ≤ distinctAt x y k q + revisit x y k q := by
  unfold chosen oneMark distinctAt twoMarks revisit
  rw [sum_mul,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  by_cases hi : (orbit q.2 i).card = k
  · simp only [hi,ite_true]
    simp only [orbit,sum_filter,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun j _ => ?_
    unfold atSites
    by_cases hj : (univ.filter (q.2.SameCycle j)).card = k
    · simp only [hj,ite_true]
      split <;> simp
    simp only [hj,ite_false,mul_zero,zero_add]
    split
    · exact mul_nonneg (flag_nonneg _) (flag_nonneg _)
    rw [mul_zero]
  simp [hi]

theorem revisit_avg (hs : sparse A η) (x : Site L) (k : ℕ) (q : Tip (Site L) (L^3)) :
    A.eval (fun y => revisit x y k q) ≤ chosen k L q x * ((k:ℝ) * η) := by
  unfold revisit chosen oneMark
  rw [A.eval_sum univ (fun i y => if (orbit q.2 i).card = k then
    atSite x i (place q.1) * (∑ j ∈ orbit q.2 i, atSite y j (place q.1)) else 0), sum_mul]
  refine sum_le_sum fun i _ => ?_
  by_cases hi : (orbit q.2 i).card = k
  · simp only [hi,ite_true,Weighted.eval_mul]
    apply mul_le_mul_of_nonneg_left _ (flag_nonneg _)
    rw [A.eval_sum (orbit q.2 i) (fun j y => atSite y j (place q.1))]
    exact (sum_le_sum fun j _ => hs (place q.1 j)).trans_eq (by
      rw [sum_const,hi,nsmul_eq_mul])
  simp [hi,Weighted.eval_const]

theorem chosen_le (x : Site L) (k : ℕ) (q : Tip (Site L) (L^3)) :
    chosen k L q x ≤ number q.1 x := by
  conv_rhs => rw [← occupation_place q.1,number_eq_sum,Nat.cast_sum]
  unfold chosen oneMark
  refine sum_le_sum fun i _ => ?_
  simp only [atSite,flag,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
  split_ifs <;> norm_num

theorem cross_root [NeZero L] (hs : sparse A η) (hη : 0 ≤ η) (x : Site L) (k : ℕ) :
    A.eval (fun y => P.law.eval (fun q => chosen k L q x * chosen k L q y)) ≤
      A.eval (fun y => P.law.eval (distinctAt x y k)) + k * η := by
  have hh := A.eval_mono fun y _ => P.law.eval_mono fun q _ => split_roots x y k q
  simp only [Weighted.eval_add] at hh
  refine hh.trans (add_le_add le_rfl ?_)
  rw [A.eval_swap]
  have h := P.law.eval_mono fun q _ => (revisit_avg hs x k q).trans
    (mul_le_mul_of_nonneg_right (chosen_le x k q) (by positivity))
  rwa [Weighted.eval_right,site_one,one_mul] at h

end Mott.Tags
