module

public import Sweep.ShardEnergy

/-! # The cost of joining at most k neighbouring marked segments -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Wind.Resolvent
set_option synthInstance.maxSize 512

variable {α : Type} [Fintype α] {f g : Perm α} {x y z a b : α}
  {B P C : Finset α} {q d : α → ℝ}


variable {U T V A : Finset α} {h j k m : ℕ} {i : α}


namespace TestSet
variable (G : TestSet α) {J : ℝ}


def markLoss (J : ℝ) (k : ℕ) := 2 + (1+J)*(k:ℝ)^2

theorem mark_join (hJ : 1 ≤ J) (k : ℕ) (a b c d : ℝ)
    (he : b^2 ≤ (k:ℝ)^2*d) (ha : a^2 ≤ c+d) (hd : 0 ≤ d) :
    (a+b)^2 ≤ (1+1/J)*c + markLoss J k*d := by
  have hj : 0 < J := by linarith
  have h : (a+b)^2 ≤ (1+1/J)*a^2 + (1+J)*b^2 := by
    field_simp
    linarith only [sq_nonneg (a-J*b)]
  refine h.trans ((add_le_add (mul_le_mul_of_nonneg_left ha (by positivity))
    (mul_le_mul_of_nonneg_left he (by positivity))).trans ?_)
  unfold markLoss
  have hh : 1/J ≤ 1 := (div_le_iff₀ hj).mpr (by simpa)
  linarith only [mul_le_mul_of_nonneg_right hh hd]

theorem part_join (hJ : 1 ≤ J) (h : B ∈ fragments f P) (hP : P ⊆ U)
    (hd : ¬Disjoint B U) (hk : #(B ∩ U) ≤ k) :
    G.mass B ^ 2 ≤ ∑ x ∈ B ∩ U, ((1+1/J)*G.score f U x^2 +
      markLoss J k * G.mixed f U x) := by
  rw [G.fragment_eval h hP hd,sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum]
  apply mark_join hJ
  · refine sq_sum_le_card_mul_sum_sq.trans ?_
    rw [sq,mul_assoc,mul_sum (B ∩ U) (G.mixed f U) (k:ℝ)]
    refine mul_le_mul (by exact_mod_cast hk) (sum_le_sum fun x _ => ?_)
      (sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)
    refine sq_sum_le_card_mul_sum_sq.trans ?_
    refine mul_le_mul (by exact_mod_cast (show #((B ∩ U).erase x) ≤ k from card_erase_le.trans hk)) ?_
      (sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)
    refine (sum_le_sum (fun y _ => G.cauchy (shard f U x) (shard f U y))).trans ?_
    exact sum_le_sum_of_subset_of_nonneg (erase_subset_erase _ inter_subset_right)
      (fun _ _ _ => mul_nonneg (G.nonneg _) (G.nonneg _))
  · rw [sq,sum_mul]
    simp only [mul_sum]
    rw [joint_eq,← sum_add_distrib]
    refine sum_le_sum fun x _ => add_le_add (sq _).symm.le ?_
    exact sum_le_sum_of_subset_of_nonneg (erase_subset_erase _ inter_subset_right)
      (fun _ _ _ => mul_nonneg (G.score_pos _ _ _) (G.score_pos _ _ _))
  exact sum_nonneg fun _ _ => G.mixed_pos _ _ _

end TestSet

end Mott.Wind.Resolvent
