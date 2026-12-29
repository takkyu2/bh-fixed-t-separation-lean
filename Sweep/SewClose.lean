module

public import Sweep.SewCut

/-! # Closing the last label of a deleted cycle -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep

variable {L n : ℕ} {v g : ℝ}

namespace Kernel


variable {b c C : ℝ} {i k : Label L} {w u : Label L → ℝ}
  {σ τ : Perm L} {K : Matrix (Site L) (Site L) ℝ}

theorem reclose (ht : τ i = i) (x : Others i L) (a t : Site L) :
    append i (omitOne i (append i x a ∘ τ)) t = append i x t ∘ τ := by
  rw [append_update]
  funext j
  by_cases h : j = i
  · simp [h,ht]
  have h₁ : τ j ≠ i := by rw [← ht]; exact τ.injective.ne h
  rw [Function.update_of_ne h,Function.comp_apply,Function.comp_apply]
  exact (site_other i x a ⟨τ j,h₁⟩).trans (site_other i x t ⟨τ j,h₁⟩).symm

theorem close_entry (ht : τ i = i) (hb : 0 ≤ b)
    (hw : ∀ j, 0 ≤ w j) (hu : ∀ j, 0 ≤ u j) (he : ∀ j, j ≠ i → w j = u j)
    (hK : Small K C) (hC : 0 ≤ C) (x : Others i L) (a : Site L) :
    ((L^3:ℕ):ℝ) * (∑ d, exp (cloud L b w) (append i x a)
      (Function.update (append i x a ∘ τ) i d) * K d (append i x a (τ i))) ≤
      Real.exp (2*b) * (Real.exp (6*w i)*C) * ∑ t,
        exp (cloud L b u) (append i x t) (append i x t ∘ τ) := by
  let r := ∑ t, exp (cloud L b u) (append i x t) (append i x t ∘ τ)
  have h₀ : 0 ≤ r := sum_nonneg fun _ _ => heat_pos (cloud_off b hu) _ _
  have hk := ((Small.single (L := L) (hw i)).mul hK hC)
  have hs := (single_le_sum (s := univ) (f := fun j => (singleHeat L (w i) * K) a j)
    (fun j _ => hk.positive a j) (mem_univ a)).trans (hk.rows a)
  rw [ht,site_self,mul_right_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hs (mul_nonneg (Real.exp_pos _).le h₀))
  rw [Matrix.mul_apply,mul_sum,mul_sum]
  refine sum_le_sum fun d _ => ?_
  rw [← mul_assoc,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (hK.positive d a)
  have h := replace_particle i hb hw hu he x (omitOne i (append i x a ∘ τ)) a d
  conv_lhs at h => rw [append_update]
  simp only [reclose ht] at h
  exact h

theorem close_thread (ht : τ i = i) (hb : 0 ≤ b)
    (hw : ∀ j, 0 ≤ w j) (hu : ∀ j, 0 ≤ u j) (he : ∀ j, j ≠ i → w j = u j)
    (hK : Small K C) (hC : 0 ≤ C) :
    thread b w τ i K ≤ Real.exp (2*b) * (Real.exp (6*w i)*C) * sewn b u τ := by
  have hv : 0 < ((L^3:ℕ):ℝ) := Nat.cast_pos.mpr (Fin.pos i)
  unfold thread sewn
  rw [← (join i L).sum_comp, ← (join i L).sum_comp,Fintype.sum_prod_type,
    Fintype.sum_prod_type,mul_sum]
  refine sum_le_sum fun x _ => ?_
  apply le_of_mul_le_mul_left _ hv
  rw [mul_sum]
  refine (sum_le_sum fun a _ => close_entry ht hb hw hu he hK hC x a).trans ?_
  rw [sum_const,card_univ,Mott.site_card,nsmul_eq_mul]
  exact le_rfl

end Kernel
end Sweep
