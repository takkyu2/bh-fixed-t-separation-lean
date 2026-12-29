module

public import Sweep.CurrentDiagonal

/-! # Unconditional current covariance estimate, also with a subgroup of seam permutations -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep.Current

open Kernel
variable {L n : ℕ} {v g : ℝ} {j : Label L} {e : Edge L}
  {x y : Config L} {σ : Perm L} {q : Event L → ℝ}

variable (H₀ : Subgroup (Perm L))


theorem estimate [NeZero L] (hv : 0 ≤ v) (hg : 0 ≤ g) (h : Oriented q) :
    ∃ m : ℝ, HasSum (fun n => bill H₀ v g (fun w : Word L n => line q w ^ 2)) m ∧
      m ≤ v / ((L^3:ℕ):ℝ) * (∑ e, ∑ j, q (some (e,j)) ^ 2) *
        ∑ r : H₀, law v g r.val := by
  obtain ⟨m,hs,hb⟩ := bound H₀ hv hg h
  refine ⟨m,hs,hb.trans ?_⟩
  rw [insertion H₀ v g h.1,← bill_total H₀ hv hg]
  simp only [mul_sum,sum_mul]
  refine sum_le_sum fun e _ => sum_le_sum fun j _ => ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (branch_le H₀ v g j (src e) (dst e)) (mul_nonneg hv (sq_nonneg (q (some (e,j))))))
    (factor_pos L hv hg).le).trans_eq ?_
  ring

theorem whole [NeZero L] (hv : 0 ≤ v) (hg : 0 ≤ g) (h : Oriented q) :
    ∃ m : ℝ, HasSum (fun n => ∑ a : History L n, mass v g a * line q a.2.2 ^ 2) m ∧
      m ≤ v / ((L^3:ℕ):ℝ) * ∑ e, ∑ j, q (some (e,j)) ^ 2 := by
  obtain ⟨m,hs,hb⟩ := estimate (⊤ : Subgroup (Perm L)) hv hg h
  let t : (⊤ : Subgroup (Perm L)) ≃* Perm L := Subgroup.topEquiv
  have he (f : Perm L → ℝ) : ∑ r : (⊤ : Subgroup (Perm L)), f r.val = ∑ r, f r :=
    t.sum_comp f
  rw [he (law v g),law_total L hv hg,mul_one] at hb
  refine ⟨m,?_,hb⟩
  apply hs.congr_fun
  intro n
  simp only [History,Fintype.sum_prod_type]
  symm
  exact he (fun r => ∑ x : Config L, ∑ w : Word L n, mass v g (r,x,w) * line q w ^ 2)

theorem orientation (hz : q none = 0)
    (ho : ∀ x i j, q (some ((x,i,false),j)) = -q (some ((x,i,true),j))) : Oriented q := by
  refine ⟨hz,?_⟩
  rintro ⟨x,i,b⟩ j
  cases b
  · change q (some ((x,i,true),j)) = -q (some ((x,i,false),j))
    rw [ho,neg_neg]
  exact ho x i j

end Sweep.Current
