module

public import Sweep.SeamThread

/-! # Moving an open end one predecessor back along its permutation cycle -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep

variable {L n : ℕ} {v g : ℝ}

namespace Kernel


variable {b c C : ℝ} {i k : Label L} {w u : Label L → ℝ}
  {σ τ : Perm L} {K : Matrix (Site L) (Site L) ℝ}

theorem reinsert (ht : τ i = i) (hk : k ≠ i)
    (x : Others i L) (a t : Site L) :
    append i (omitOne i (append i x a ∘ (τ * Equiv.swap i k : Perm L))) t =
      Function.update (append i x t ∘ τ) k a := by
  rw [append_update]
  funext j
  by_cases h : j = i
  · subst j
    simp [Ne.symm hk,ht]
  rw [Function.update_of_ne h]
  by_cases h' : j = k
  · subst j
    simp [ht]
  have h₁ : τ j ≠ i := ht ▸ (τ.injective.ne h)
  rw [Function.update_of_ne h',Function.comp_apply,Function.comp_apply,
    Equiv.Perm.mul_apply,Equiv.swap_apply_of_ne_of_ne h h']
  exact (site_other i x a ⟨τ j,h₁⟩).trans (site_other i x t ⟨τ j,h₁⟩).symm

theorem cut_entry (ht : τ i = i) (hk : k ≠ i) (hb : 0 ≤ b)
    (hw : ∀ j, 0 ≤ w j) (hu : ∀ j, 0 ≤ u j) (he : ∀ j, j ≠ i → w j = u j)
    (hK : ∀ a d, 0 ≤ K a d) (x : Others i L) (a : Site L) :
    let σ := τ * Equiv.swap i k
    ((L^3:ℕ):ℝ) * (∑ d, exp (cloud L b w) (append i x a)
      (Function.update (append i x a ∘ σ) i d) * K d (append i x a (σ i))) ≤
      Real.exp (2*b) * ∑ t, exp (cloud L b u) (append i x t)
        (Function.update (append i x t ∘ τ) k a) *
        (singleHeat L (w i) * K) a (append i x t (τ k)) := by
  intro σ
  have ht' : τ k ≠ i := by rw [← ht]; exact τ.injective.ne hk
  have heq (t) : append i x t (τ k) = append i x a (σ i) := by
    simp only [σ,Equiv.Perm.mul_apply,Equiv.swap_apply_left]
    exact (site_other i x t ⟨τ k,ht'⟩).trans (site_other i x a ⟨τ k,ht'⟩).symm
  simp only [heq,← sum_mul, ← mul_assoc]
  rw [Matrix.mul_apply, mul_sum,mul_sum]
  refine sum_le_sum fun d _ => ?_
  rw [← mul_assoc,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (hK d _)
  have h := replace_particle i hb hw hu he x (omitOne i (append i x a ∘ σ)) a d
  conv_lhs at h => rw [append_update]
  simp only [σ,reinsert ht hk] at h
  exact h

theorem cut (ht : τ i = i) (hk : k ≠ i) (hb : 0 ≤ b)
    (hw : ∀ j, 0 ≤ w j) (hu : ∀ j, 0 ≤ u j) (he : ∀ j, j ≠ i → w j = u j)
    (hK : ∀ a d, 0 ≤ K a d) :
    ((L^3:ℕ):ℝ) * thread b w (τ * Equiv.swap i k) i K ≤
      Real.exp (2*b) * thread b u τ k (singleHeat L (w i) * K) := by
  unfold thread
  rw [← (join i L).sum_comp, ← (join i L).sum_comp,Fintype.sum_prod_type,
    Fintype.sum_prod_type,mul_sum,mul_sum]
  refine sum_le_sum fun x _ => ?_
  conv_rhs => rw [sum_comm]
  rw [mul_sum,mul_sum]
  exact sum_le_sum fun a _ => cut_entry ht hk hb hw hu he hK x a

end Kernel
end Sweep
