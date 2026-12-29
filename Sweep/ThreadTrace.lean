module

public import Sweep.LockedGram

/-! # A transfer through one free heat kernel costs at most its row sum -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep

variable {L n : ℕ} {v g : ℝ}

namespace Kernel


variable {b c C : ℝ} {i k : Label L} {w u : Label L → ℝ}
  {σ τ : Perm L} {K : Matrix (Site L) (Site L) ℝ}

theorem transfer (k : Label L) (f : Config L → ℝ) (K : Matrix (Site L) (Site L) ℝ) :
    ∑ x : Config L, ∑ a, f (Function.update x k a) * K a (x k) =
      ∑ x : Config L, ∑ a, f x * K (x k) a := by
  let s : Config L × Site L → Config L × Site L := fun p => (Function.update p.1 k p.2,p.1 k)
  have hi : Function.Involutive s := by rintro ⟨x,a⟩; simp [s]
  have hh := Equiv.sum_comp (Function.Involutive.toPerm s hi)
    (fun p : Config L × Site L => f p.1 * K (p.1 k) p.2)
  simpa [s,Function.Involutive.toPerm,Fintype.sum_prod_type] using hh

def lockedSum (i : Label L) (b v : ℝ) :=
  ∑ τ : lock i, sewn b (fun _ => v) τ.val

theorem thread_trace (i k : Label L) (b : ℝ) (hv : 0 ≤ v) :
    ∑ τ : lock i, thread b (fun _ => v) τ.val k (singleHeat L v) ≤
      Real.exp (6*v) * lockedSum i b v := by
  let K := singleHeat L v
  let f := fun x => fixedHeat b v i x x
  have ee : lockedSum i b v = ∑ x, f x := by
    unfold lockedSum sewn f fixedHeat; exact sum_comm
  have h₁ : ∑ x : Config L, ∑ a, f x * K (x k) a ≤ Real.exp (6*v) * lockedSum i b v := by
    rw [ee,mul_sum]
    refine sum_le_sum fun x _ => ?_
    rw [← mul_sum,mul_comm]
    exact mul_le_mul_of_nonneg_right (single_row hv _) (locked_pos b hv _ _ _)
  have h₂ : ∑ x : Config L, ∑ a, f x * K a (x k) ≤ Real.exp (6*v) * lockedSum i b v := by
    refine le_trans (le_of_eq ?_) h₁
    exact sum_congr rfl fun x _ => sum_congr rfl fun a _ =>
      congrArg (f x * ·) (single_symm v a _)
  have h₃ := add_le_add ((transfer k f K).le.trans h₁) h₂
  rw [sum_thread]
  apply le_of_mul_le_mul_left _ zero_lt_two
  rw [two_mul (Real.exp _ * _)]
  refine le_trans ?_ h₃
  rw [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  rw [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun a _ => ?_
  rw [← add_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (locked_bound b v i _ _) (single_pos hv _ _)

def release (i : Label L) : Label L × ↥(lock i) ≃ Perm L where
  toFun p := p.2.val * Equiv.swap i p.1
  invFun σ := (σ.symm i,⟨σ * Equiv.swap i (σ.symm i), by
    change (σ * Equiv.swap i (σ.symm i)) i = i
    simp⟩)
  left_inv := by
    rintro ⟨k,τ⟩
    have hi : (τ.val * Equiv.swap i k).symm i = k :=
      (Equiv.symm_apply_eq _).mpr (by simp [locked])
    simp only [hi,Prod.mk.injEq,true_and]
    exact Subtype.ext (by simp [mul_assoc])
  right_inv := by intro σ; simp [mul_assoc]

end Kernel
end Sweep
