module

public import Sweep.LogTail
public import Sweep.CommonMass

/-! # A finite logarithmic lower bound on the true pair probability -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep

variable {L n : ℕ} {v g : ℝ}


theorem pair_floor (hL : 3 ≤ L) (k : ℕ) (σ : Perm L) :
    k * fraction k σ ≤ ((L^3:ℕ):ℝ) * pair σ := by
  have hn : 2 ≤ L^3 := by have := Nat.pow_le_pow_left hL 3; omega
  have hp : 1 < ((L^3:ℕ):ℝ) := by exact_mod_cast hn
  have h : (k:ℝ) * fraction k σ ≤ (((L^3:ℕ):ℝ)-1) * pair σ := by
    rw [fraction,pair,← mul_div_assoc,← div_div,
      mul_div_cancel₀ _ (by linarith : (↑(L^3:ℕ):ℝ)-1 ≠ 0),mul_sum]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    refine sum_le_sum fun j _ => ?_
    rw [card_erase_of_mem (show j ∈ orbit σ j from Mott.orbit_self _ _)]
    split
    · rw [mul_one]; exact Nat.cast_le.mpr (by omega)
    rw [mul_zero]; positivity
  exact h.trans (mul_le_mul_of_nonneg_right (sub_le_self _ zero_le_one)
    (Mott.pair_nonneg hn σ))

theorem pair_lower_tail (hv : 0 ≤ v) (hg : 0 ≤ g) (hL : 3 ≤ L) (k : ℕ) :
    k * tail v g k L ≤ ((L^3:ℕ):ℝ) * P₂ v g L := by
  rw [tail,P₂,mul_sum,mul_sum]
  refine sum_le_sum fun σ _ => ?_
  rw [mul_left_comm,mul_left_comm (↑(L^3:ℕ):ℝ)]
  exact mul_le_mul_of_nonneg_left (pair_floor hL k σ) (law_nonneg hv hg σ)

theorem log_pair_estimate {d : ℕ} (hv : 0 ≤ v) (hg : 0 ≤ g) (hL : 3 ≤ L)
    (hd : 0 < d) (he : 2*d ≤ L^3)
    (ht : 31/32 ≤ tail v g (L^3 / d) L) :
    31 / (64 * (d:ℝ)) ≤ P₂ v g L := by
  let k := L^3 / d
  have hk : 2 ≤ k := (Nat.le_div_iff_mul_le hd).mpr he
  have hf : L^3 ≤ 2*k*d :=
    (Nat.lt_mul_div_succ (L^3) hd).le.trans
      ((Nat.mul_le_mul_left _ (show k+1 ≤ 2*k by omega)).trans_eq (mul_comm _ _))
  have hp : (0:ℝ) < (L^3:ℕ) := by positivity
  have hu := (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) k)).trans
    (pair_lower_tail hv hg hL k)
  apply le_of_mul_le_mul_left _ hp
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  have hf' : (↑(L^3:ℕ):ℝ) ≤ 2*k*d := by exact_mod_cast hf
  linarith only [hf',mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg (α := ℝ) d)]

end Sweep

