module

public import Sweep.CurrentSum

/-! # Real Gram bound with arbitrary restrictions by a permutation subgroup -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep.Current

open Kernel
variable {L n : ℕ} {v g : ℝ} {j : Label L} {e : Edge L}
  {x y : Config L} {σ : Perm L} {q : Event L → ℝ}

variable (H₀ : Subgroup (Perm L))


def pooled (b v : ℝ) (x y : Config L) :=
  ∑ τ : H₀, exp (bulk L b v) x (y ∘ τ.val)

theorem pool_rename (b v : ℝ) (x y : Config L) (r : H₀) :
    pooled H₀ b v (x ∘ r.val) y = pooled H₀ b v x y := by
  rw [pooled,pooled,← Equiv.sum_comp (Equiv.mulRight r)]
  refine sum_congr rfl fun s _ => ?_
  exact exp_permute (rename r.val) (bulk_rename b v r.val) x (y ∘ s.val)

def projectHalf (b v : ℝ) (x z : Config L) :=
  ∑ r : H₀, half L b v (x ∘ r.val) z

theorem pooled_gram (b v : ℝ) (x y : Config L) :
    (Fintype.card ↥(H₀) : ℝ) * pooled H₀ b v x y =
      ∑ z, projectHalf H₀ b v x z * projectHalf H₀ b v y z := by
  rw [← nsmul_eq_mul, ← card_univ,← sum_const]
  conv_lhs => arg 2; ext r; rw [← pool_rename H₀ b v x y r]
  simp only [projectHalf,pooled,factor_half,sum_mul]
  simp only [mul_sum]
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

theorem pooled_bound (b v : ℝ) (x y : Config L) :
    2*pooled H₀ b v x y ≤ pooled H₀ b v x x + pooled H₀ b v y y := by
  have hp : 0 < (Fintype.card ↥(H₀):ℝ) := by positivity
  apply le_of_mul_le_mul_left _ hp
  rw [mul_add,mul_left_comm _ (2:ℝ),pooled_gram,pooled_gram,pooled_gram,mul_sum,
    ← sum_add_distrib]
  exact sum_le_sum fun z _ => by nlinarith only [sq_nonneg (projectHalf H₀ b v x z - projectHalf H₀ b v y z)]

theorem projected_eq (v g : ℝ) (x y : Config L) :
    projected H₀ v g x y = Real.exp (shift L v g) * pooled H₀ (v*g) v x y := by
  have he : joiner H₀ * exp (walk L v g) = exp (walk L v g) * joiner H₀ :=
    (Mott.exp_intertwine (walk_commute H₀ v g).eq.symm).symm
  rw [projected,he,right_seal,walk,Mott.exp_shift,pooled,mul_sum]
  rfl

theorem projected_bound (v g : ℝ) (x y : Config L) :
    2 * projected H₀ v g x y ≤ projected H₀ v g x x + projected H₀ v g y y := by
  simp only [projected_eq]
  rw [← mul_add,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (pooled_bound H₀ _ _ _ _) (Real.exp_pos _).le

end Sweep.Current
