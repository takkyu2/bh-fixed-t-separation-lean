module

public import Sweep.Law

/-! # Positive matrix kernels under an averaged diagonal penalty -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep

variable {L n : ℕ} {v g : ℝ}

namespace Kernel


open Mott
variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y]
  {A B : Matrix X X ℝ} {K : Y → Matrix X X ℝ} {q : Y → X → X → ℝ}

/-- The shifts at a single step may depend on both endpoints. -/
theorem weighted_pow (ha : ∀ x y, 0 ≤ A x y)
    (hk : ∀ i x y, A x y * Real.exp (q i x y) ≤ K i x y)
    (hq : ∀ x y, 0 ≤ ∑ i, q i x y)
    (n : ℕ) (t : Y → ℝ) (ht : 0 ≤ ∑ i, t i) (x y : X) :
    Fintype.card Y * (A^n) x y ≤ ∑ i, Real.exp (t i) * (K i^n) x y := by
  induction n generalizing t y with
  | zero =>
    simp only [pow_zero, ← sum_mul]
    apply mul_le_mul_of_nonneg_right _ (by simp only [Matrix.one_apply]; split <;> simp)
    have he := sum_le_sum (s := univ) fun i _ => Real.add_one_le_exp (t i)
    rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one] at he
    exact (le_add_of_nonneg_left ht).trans he
  | succ n ih =>
    simp only [pow_succ, Matrix.mul_apply, mul_sum]
    conv_rhs => rw [sum_comm]
    refine sum_le_sum fun z _ => ?_
    have hh := ih (fun i => t i + q i z y) (by rw [sum_add_distrib]; exact add_nonneg ht (hq z y)) z
    rw [← mul_assoc]
    refine (mul_le_mul_of_nonneg_right hh (ha z y)).trans ?_
    rw [sum_mul]
    refine sum_le_sum fun i _ => ?_
    have ho : ∀ x y, 0 ≤ K i x y :=
      fun a b => le_trans (mul_nonneg (ha a b) (Real.exp_pos _).le) (hk i a b)
    rw [Real.exp_add]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hk i z y) (entries_pow_nonneg ho _ _ _)) (Real.exp_pos (t i)).le)
    exact le_of_eq (by ring)

theorem weighted_heat (ha : ∀ x y, 0 ≤ A x y)
    (hk : ∀ i x y, A x y * Real.exp (q i x y) ≤ K i x y)
    (hq : ∀ x y, 0 ≤ ∑ i, q i x y) (x y : X) :
    Fintype.card Y * exp A x y ≤ ∑ i, exp (K i) x y := by
  refine hasSum_le (fun n => ?_) ((matrix_series_entry A x y).mul_left _)
    (hasSum_sum fun i _ => matrix_series_entry (K i) x y)
  have h := weighted_pow ha hk hq n (fun _ => 0) (by simp) x y
  simp only [Real.exp_zero,one_mul] at h
  simp only [smul_eq_mul,← mul_sum,mul_left_comm (Fintype.card Y : ℝ)]
  exact mul_le_mul_of_nonneg_left h (by positivity)

def PositiveOff (A : Matrix X X ℝ) := ∀ x y, x ≠ y → 0 ≤ A x y

theorem exists_shift (ha : PositiveOff A) (C : ℝ) :
    ∃ b : ℝ, (∀ x y, 0 ≤ (A + b • (1 : Matrix X X ℝ)) x y) ∧ ∀ x, C ≤ A x x + b := by
  obtain ⟨b,hb⟩ := (Set.finite_range (fun x => max C 0 - A x x)).bddAbove
  have ht (x : X) : max C 0 ≤ A x x + b := by
    linarith only [show max C 0 - A x x ≤ b from hb ⟨x,rfl⟩]
  refine ⟨b,fun x y => ?_,fun x => (le_max_left _ _).trans (ht x)⟩
  simp only [Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply,smul_eq_mul]
  split
  next h => subst y; rw [mul_one]; exact (le_max_right _ _).trans (ht x)
  next h => rw [mul_zero,add_zero]; exact ha x y h

theorem heat_pos (ha : PositiveOff A) (x y : X) : 0 ≤ exp A x y := by
  obtain ⟨b,hb,_⟩ := exists_shift ha 0
  have h := exp_entry_nonneg hb x y
  rw [exp_shift,Matrix.smul_apply,smul_eq_mul] at h
  exact nonneg_of_mul_nonneg_right h (Real.exp_pos _)

theorem heat_mono (ha : PositiveOff A) (hab : ∀ x y, A x y ≤ B x y) (x y : X) :
    exp A x y ≤ exp B x y := by
  obtain ⟨b,hb,_⟩ := exists_shift ha 0
  have h := weighted_heat (K := fun _ : Unit => B + b • (1 : Matrix X X ℝ))
    (q := fun _ _ _ => 0) hb (by
      intro _ i j
      simp only [Real.exp_zero,mul_one,Matrix.add_apply]
      exact add_le_add_left (hab i j) _) (by simp) x y
  simp only [Fintype.card_unit,Nat.cast_one,one_mul,Fintype.sum_unique,exp_shift,
    Matrix.smul_apply,smul_eq_mul] at h
  exact le_of_mul_le_mul_left h (Real.exp_pos _)

end Kernel
end Sweep
