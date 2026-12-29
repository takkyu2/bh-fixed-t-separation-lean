module

public import Sweep.DeleteLabel

/-! # Closing a wire through one specified matrix on the lattice -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep

variable {L n : ℕ} {v g : ℝ}

namespace Kernel


variable {b c C : ℝ} {i k : Label L} {w u : Label L → ℝ}
  {σ τ : Perm L} {K : Matrix (Site L) (Site L) ℝ}

def thread (b : ℝ) (w : Label L → ℝ) (σ : Perm L) (i : Label L)
    (K : Matrix (Site L) (Site L) ℝ) :=
  ∑ x : Config L, ∑ d, exp (cloud L b w) x (Function.update (x ∘ σ) i d) * K d (x (σ i))

def sewn (b : ℝ) (w : Label L → ℝ) (σ : Perm L) :=
  ∑ x : Config L, exp (cloud L b w) x (x ∘ σ)

theorem uniform_sewn (v g : ℝ) (σ : Perm L) :
    sewn (v*g) (fun _ => v) σ = seam v g σ := by rw [sewn,cloud_eq]; rfl

theorem thread_one (b : ℝ) (w : Label L → ℝ) (σ : Perm L) (i : Label L) :
    thread b w σ i 1 = sewn b w σ := by
  unfold thread sewn
  refine sum_congr rfl fun x _ => ?_
  rw [show x (σ i) = (x ∘ σ) i from rfl]
  simp only [Matrix.one_apply,mul_ite,mul_one,mul_zero,Fintype.sum_ite_eq',Function.update_eq_self]

theorem remaining_le (i : Label L) : Fintype.card (Remaining i) ≤ L^3 :=
  (Fintype.card_subtype_le _).trans_eq (Fintype.card_fin _)

theorem replace_particle (i : Label L) (hb : 0 ≤ b)
    (hw : ∀ j, 0 ≤ w j) (hu : ∀ j, 0 ≤ u j) (he : ∀ j, j ≠ i → w j = u j)
    (x y : Others i L) (a d : Site L) :
    ((L^3 : ℕ):ℝ) * exp (cloud L b w) (append i x a) (append i y d) ≤
      (Real.exp (2*b) * ∑ t, exp (cloud L b u) (append i x t) (append i y t)) *
        singleHeat L (w i) a d := by
  have h := mul_le_mul_of_nonneg_left (delete_bound i hb hw x y a d)
    (Nat.cast_nonneg (α := ℝ) (L^3))
  rw [← mul_assoc,show part i w = part i u from funext fun j => he _ j.property] at h
  exact h.trans (mul_le_mul_of_nonneg_right (return_bound i hb hu (remaining_le i) x y)
    (single_pos (hw _) _ _))

structure Small (K : Matrix (Site L) (Site L) ℝ) (C : ℝ) : Prop where
  positive : ∀ x y, 0 ≤ K x y
  rows : ∀ x, ∑ y, K x y ≤ C

theorem Small.unit (L : ℕ) : Small (1 : Matrix (Site L) (Site L) ℝ) 1 := by
  constructor
  · intro x y; simp only [Matrix.one_apply]; split <;> simp
  intro x; simp [Matrix.one_apply]

theorem Small.single (hc : 0 ≤ c) : Small (singleHeat L c) (Real.exp (6*c)) :=
  ⟨single_pos hc,single_row hc⟩

theorem Small.mul {M : Matrix (Site L) (Site L) ℝ} (h : Small K C) (hm : Small M c)
    (hc : 0 ≤ c) : Small (K * M) (C*c) := by
  constructor
  · intro x y
    exact sum_nonneg fun j _ => mul_nonneg (h.positive x j) (hm.positive j y)
  intro x
  simp only [Matrix.mul_apply]
  rw [sum_comm]
  refine le_trans (sum_le_sum (g := fun j => K x j * c) fun j _ => ?_) ?_
  · rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (hm.rows j) (h.positive x j)
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (h.rows x) hc

end Kernel
end Sweep
