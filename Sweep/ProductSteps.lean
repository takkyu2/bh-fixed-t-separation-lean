module

public import Sweep.TagSector

/-! # Domination by two independent tags on the same occupation background -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott.Tags
set_option synthInstance.maxSize 512


variable {I J A : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {U V : Matrix I I ℝ} {H G : Matrix J J ℝ} {e : I × I ≃ J} {n : ℕ}

structure PairUpper (e : I × I ≃ J) (U : Matrix I I ℝ) (H : Matrix J J ℝ) : Prop where
  left : ∀ a b, 0 ≤ U a b
  right : ∀ a b, 0 ≤ H a b
  bound : ∀ a b c d, H (e (a,c)) (e (b,d)) ≤ U a b * U c d

omit [DecidableEq I] [DecidableEq J] in
theorem PairUpper.mul (h : PairUpper e U H) (g : PairUpper e V G) :
    PairUpper e (U*V) (H*G) := by
  constructor
  · intro a b
    rw [Matrix.mul_apply]
    exact sum_nonneg fun x _ => mul_nonneg (h.left _ _) (g.left _ _)
  · intro a b
    rw [Matrix.mul_apply]
    exact sum_nonneg fun x _ => mul_nonneg (h.right _ _) (g.right _ _)
  intro a b c d
  rw [Matrix.mul_apply,← Equiv.sum_comp e,Fintype.sum_prod_type,Matrix.mul_apply,
    Matrix.mul_apply,sum_mul]
  refine sum_le_sum fun x _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun y _ => ?_
  exact (mul_le_mul (h.bound _ _ _ _) (g.bound _ _ _ _) (g.right _ _)
    (mul_nonneg (h.left _ _) (h.left _ _))).trans_eq (by ring)

theorem PairUpper.run {T : A → Matrix I I ℝ} {W : A → Matrix J J ℝ}
    (p : Fin (n+1) → A) (h : ∀ a, PairUpper e (T a) (W a)) :
    PairUpper e (run T p) (run W p) := by
  induction n with
  | zero => rw [run_single,run_single]; exact h _
  | succ n ih =>
    rw [← Fin.cons_self_tail p,run_cons,run_cons]
    exact (h _).mul (ih (Fin.tail p))

omit [DecidableEq I] [DecidableEq J] in
theorem PairUpper.close (h : PairUpper e U H) {τ : Equiv.Perm J} {σ : Equiv.Perm I}
    (he : ∀ x y, τ (e (x,y)) = e (σ x,σ y)) : cut H τ ≤ (cut U σ)^2 := by
  unfold cut
  rw [← Equiv.sum_comp e,Fintype.sum_prod_type,sq,sum_mul]
  refine sum_le_sum fun x _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun y _ => ?_
  rw [he]; exact h.bound _ _ _ _

end Mott.Tags

