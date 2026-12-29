module

public import Sweep.LoadProduct

/-! # From a pointwise correlation estimate to variance for an arbitrary diffuse test -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Tags
set_option synthInstance.maxSize 512

open Patch Catalogue
variable {R L k n m d K : ℕ} {r t h w β ε b : ℝ}
  {x y : Site L}

open Profile
variable {Ω : Type} [NeZero L] {Y : Weighted Ω} {A : Weighted (Site L)}
  {f : Ω → Site L → ℝ} {z η c : ℝ}

def quiet (Y : Weighted Ω) (A : Weighted (Site L)) (f : Ω → Site L → ℝ) (z : ℝ) :=
  Y.eval (fun q => (A.eval (f q))^2) ≤ (Y.eval (fun q => A.eval (f q)))^2 + z

omit [NeZero L] in
theorem quiet.centered (h : quiet Y A f z) (hy : Y.total = 1) :
    Y.eval (fun q => (A.eval (f q) - Y.eval (fun r => A.eval (f r)))^2) ≤ z := by
  unfold quiet at h
  simp only [sub_sq,Weighted.eval_add,Weighted.eval_sub,Weighted.eval_right,Weighted.eval_mul,
    Weighted.const_eval _ hy]
  linarith only [h]

theorem near_eval (ha : A.total = 1) (hs : sparse A η) (hw : width R ≤ L) (hη : 0 ≤ η) :
    A.eval (fun x => A.eval (fun y => flag (separation x y ≤ R))) ≤
      η * (width R:ℝ)^3 := by
  refine A.eval_upper ha fun x _ => ?_
  rw [← evaluate A]
  exact (sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (hs y) (flag_nonneg _)).trans
    (by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (ball_sum hw x) hη)

omit [NeZero L] in
theorem mean_square (Y : Weighted Ω) (A : Weighted (Site L)) (f : Ω → Site L → ℝ) :
    Y.eval (fun q => (A.eval (f q))^2) =
      A.eval (fun x => A.eval (fun y => Y.eval (fun q => f q x * f q y))) := by
  have he (q) : (A.eval (f q))^2 =
      A.eval (fun x => A.eval (fun y => f q x * f q y)) := by
    simp only [Weighted.eval_mul,Weighted.eval_right,sq]
  simp_rw [he]
  rw [Y.eval_swap]
  exact A.eval_congr fun x _ => Y.eval_swap A (fun q y => f q x * f q y)

theorem quiet_of_corr (ha : A.total = 1) (hs : sparse A η) (hw : width R ≤ L)
    (hη : 0 ≤ η) (hc : 0 ≤ c)
    (hf : ∀ x y, Y.eval (fun q => f q x * f q y) ≤
      Y.eval (fun q => f q x) * Y.eval (fun q => f q y) + z + c * flag (separation x y ≤ R)) :
    quiet Y A f (z + c * (η * (width R:ℝ)^3)) := by
  rw [quiet,mean_square,Y.eval_swap A f]
  refine (A.eval_mono fun x _ => A.eval_mono fun y _ => hf x y).trans ?_
  simp only [Weighted.eval_add,Weighted.eval_mul,Weighted.eval_right,Weighted.const_eval _ ha,sq]
  rw [add_assoc]
  exact add_le_add le_rfl (add_le_add le_rfl (mul_le_mul_of_nonneg_left (near_eval ha hs hw hη) hc))

omit [NeZero L] in
theorem quiet.increase {z' : ℝ} (h : quiet Y A f z) (hh : z ≤ z') : quiet Y A f z' :=
  h.trans (add_le_add le_rfl hh)

end Mott.Tags
