module

public import Sweep.HopMoment
public import Sweep.ThreadTrace

/-! # A single amplified leg inside an arbitrary cycle, including at zero coupling -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep

variable {L n : ℕ} {v g : ℝ}

namespace Kernel

variable {b c C : ℝ} {i k : Label L} {σ τ : Perm L}

theorem thread_amplified (i k : Label L) (b : ℝ) (hv : 0 ≤ v) (hc : 0 ≤ c) :
    ∑ τ : lock i, thread b (fun _ => v) τ.val k (singleHeat L c) ≤
      Real.exp (6*c) * lockedSum i b v := by
  let K := singleHeat L c
  let f := fun x => fixedHeat b v i x x
  have ee : lockedSum i b v = ∑ x, f x := by
    unfold lockedSum sewn f fixedHeat; exact sum_comm
  have h₁ : ∑ x : Config L, ∑ a, f x * K (x k) a ≤ Real.exp (6*c) * lockedSum i b v := by
    rw [ee,mul_sum]
    refine sum_le_sum fun x _ => ?_
    rw [← mul_sum,mul_comm]
    exact mul_le_mul_of_nonneg_right (single_row hc _) (locked_pos b hv _ _ _)
  have h₂ : ∑ x : Config L, ∑ a, f x * K a (x k) ≤ Real.exp (6*c) * lockedSum i b v := by
    refine le_trans (le_of_eq ?_) h₁
    exact sum_congr rfl fun x _ => sum_congr rfl fun a _ =>
      congrArg (f x * ·) (single_symm c a _)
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
  exact mul_le_mul_of_nonneg_right (locked_bound b v i _ _) (single_pos hc _ _)

theorem tilt_one (hb : 0 ≤ b) (hv : 0 ≤ v) (hc : 0 ≤ c) (i : Label L) :
    (∑ σ, sewn b (changed v c {i}) σ) ≤
      2 * Real.exp (2*b+6*c) * ∑ σ, sewn b (fun _ : Label L => v) σ := by
  let A := lockedSum i b v
  let a := Real.exp (2*b+6*c) * A
  let t (k : Label L) := ∑ τ : lock i, sewn b (changed v c {i}) (τ.val * Equiv.swap i k)
  have ha : a ≤ Real.exp (2*b+6*c) * ∑ σ, sewn b (fun _ : Label L => v) σ := by
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    have he : ∀ τ, τ ∈ (univ : Finset (Perm L)).filter (fun τ => τ i = i) ↔ τ ∈ lock i := by
      intro τ; rw [mem_filter]; exact and_iff_right (mem_univ _)
    unfold A lockedSum
    rw [← sum_subtype _ he (sewn b (fun _ => v))]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun σ _ _ => sum_nonneg fun _ _ => heat_pos (cloud_off b (fun _ => hv)) _ _)
  have h₀ : t i ≤ a := by
    unfold t a A lockedSum
    simp only [show Equiv.swap i i = (1 : Perm L) from Equiv.swap_self i,mul_one,mul_sum]
    refine sum_le_sum fun τ _ => ?_
    have h := close_thread (locked τ) hb (changed_pos hv hc {i}) (fun _ => hv)
      (fun j hj => by simp [changed,hj]) (Small.unit L) zero_le_one
    simpa [thread_one,changed,Real.exp_add,mul_assoc] using h
  have h₁ (k : Label L) (hk : k ≠ i) : ((L^3:ℕ):ℝ) * t k ≤ a := by
    unfold t a
    rw [Real.exp_add,mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (thread_amplified i k b hv hc)
      (Real.exp_pos _).le)
    rw [mul_sum,mul_sum]
    refine sum_le_sum fun τ _ => ?_
    have h := cut (locked τ) hk hb (changed_pos hv hc {i}) (fun _ => hv)
      (fun j hj => by simp [changed,hj]) (Small.unit L).positive
    rw [thread_one,Matrix.mul_one,show changed v c {i} i = c from ite_eq_left
      (mem_singleton_self i)] at h
    exact h
  have h₂ : ∑ k ∈ univ.erase i, t k ≤ a := by
    have hp : 0 < ((L^3:ℕ):ℝ) := Nat.cast_pos.mpr (Fin.pos i)
    apply le_of_mul_le_mul_left _ hp
    rw [mul_sum]
    refine (sum_le_sum fun k hk => h₁ k (mem_erase.mp hk).1).trans ?_
    rw [sum_const,nsmul_eq_mul]
    have hn : 0 ≤ a := mul_nonneg (Real.exp_pos _).le
      (sum_nonneg fun _ _ => sum_nonneg fun _ _ => heat_pos (cloud_off b (fun _ => hv)) _ _)
    exact mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr ((card_le_univ _).trans_eq (Fintype.card_fin _))) hn
  rw [← (release i).sum_comp,Fintype.sum_prod_type,mul_assoc,two_mul]
  rw [← add_sum_erase _ _ (mem_univ i)]
  exact (add_le_add h₀ h₂).trans (add_le_add ha ha)

end Kernel
end Sweep
