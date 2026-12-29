module

public import Sweep.ThreadTrace

/-! # A positive volume-independent probability of a one-cycle -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep

variable {L n : ℕ} {v g : ℝ}

namespace Kernel


variable {b c C : ℝ} {i k : Label L} {w u : Label L → ℝ}
  {σ τ : Perm L} {K : Matrix (Site L) (Site L) ℝ}

theorem unlocked_bound (hk : k ≠ i) (hb : 0 ≤ b) (hv : 0 ≤ v) :
    ((L^3:ℕ):ℝ) * (∑ τ : lock i, sewn b (fun _ => v) (τ.val * Equiv.swap i k)) ≤
      Real.exp (2*b+6*v) * lockedSum i b v := by
  rw [Real.exp_add,mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (thread_trace i k b hv) (Real.exp_pos _).le)
  rw [mul_sum,mul_sum]
  refine sum_le_sum fun τ _ => ?_
  have hx := cut (locked τ) hk hb (w := fun _ => v) (u := fun _ => v) (fun _ => hv)
    (fun _ => hv) (fun _ _ => rfl) (Small.unit L).positive
  rw [thread_one,Matrix.mul_one] at hx
  exact hx

theorem lock_total (i : Label L) (hb : 0 ≤ b) (hv : 0 ≤ v) :
    ∑ σ, sewn b (fun _ : Label L => v) σ ≤
      (1+Real.exp (2*b+6*v)) * lockedSum i b v := by
  let f := fun k => ∑ τ : lock i, sewn b (fun _ => v) (τ.val * Equiv.swap i k)
  rw [← (release i).sum_comp,Fintype.sum_prod_type]
  change ∑ k, f k ≤ _
  have he : f i = lockedSum i b v := by
    have h : Equiv.swap i i = (1 : Perm L) := by ext; simp
    simp only [f,h,mul_one,lockedSum]
  rw [← sum_erase_add _ _ (mem_univ i),he,add_mul,one_mul,add_comm (lockedSum _ _ _)]
  refine add_le_add_left ?_ _
  let z := Real.exp (2*b+6*v) * lockedSum i b v
  have hz : 0 ≤ z := mul_nonneg (Real.exp_pos _).le
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => heat_pos (cloud_off b (fun _ => hv)) _ _)
  have hh : 0 < ((L^3 : ℕ):ℝ) := Nat.cast_pos.mpr (Fin.pos i)
  apply le_of_mul_le_mul_left _ hh
  rw [mul_sum]
  refine le_trans (sum_le_sum (g := fun _ => z) (fun k hk =>
    unlocked_bound (mem_erase.mp hk).1 hb hv)) ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
    ((card_le_univ _).trans_eq (Fintype.card_fin _))) hz

def reserve (v g : ℝ) := 1/(1+Real.exp (2*(v*g)+6*v))

theorem reserve_pos (v g : ℝ) : 0 < reserve v g := by unfold reserve; positivity

theorem fixed_chance (i : Label L) (hv : 0 ≤ v) (hg : 0 ≤ g) :
    reserve v g ≤ ∑ σ : Perm L, if σ i = i then law v g σ else 0 := by
  have ht : ∑ σ : Perm L, (if σ i = i then law v g σ else 0) =
      ∑ τ : lock i, law v g τ.val := by
    rw [← sum_filter]
    exact sum_subtype _ (fun σ => by rw [mem_filter]; exact and_iff_right (mem_univ _)) _
  rw [ht,reserve,div_le_iff₀ (by positivity),mul_comm]
  have h := lock_total i (mul_nonneg hv hg) hv
  conv_lhs => rw [← law_total L hv hg]
  simp only [law,← sum_div,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (mul_nonneg (by positivity) (Z_pos _ hv hg).le)
  simpa only [lockedSum,uniform_sewn] using h

end Kernel
end Sweep
