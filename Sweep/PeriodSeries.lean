module

public import Sweep.PeriodBetween

/-! # A summable bound for all intermediate length tests -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Scene
set_option synthInstance.maxSize 512


open Wind Wind.Resolvent Wind.Full Spatial Sweep.Chain Sweep.FilmEnergy
variable {L M m a C j k p : ℕ} {w : ℝ}

set_option exponentiation.threshold 5500000

namespace Wide
variable (h : Wide a C m w 5000000 j)
include h


theorem head : 2/(j:ℝ)^979 ≤ 1/(j:ℝ)^970 := by
  have hp := h.cast_pos
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,
    show 979 = 9+970 by decide,pow_add]
  exact mul_le_mul_of_nonneg_right ((le_trans (by norm_num : (2:ℝ) ≤ 5) h.cast_base).trans
    (le_self_pow₀ h.cast_one (by decide))) (by positivity)

theorem telescope : 12/(j:ℝ)^979 + 1/((j+1:ℕ):ℝ)^970 ≤ 1/(j:ℝ)^970 := by
  have hp := h.cast_pos
  have h₁ : 12*((j:ℝ)+1) ≤ (j:ℝ)^9 := by
    refine le_trans ?_ (pow_le_pow_right₀ h.cast_one (by decide : 3 ≤ 9))
    have hl := h.cast_base
    linarith only [hl,mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hl 2) hp.le]
  have h₂ : (j:ℝ)^969 ≤ ((j:ℝ)+1)^969 :=
    pow_le_pow_left₀ hp.le (by linarith) _
  rw [Nat.cast_add,Nat.cast_one]
  calc
    _ ≤ 1/((j:ℝ)^970*(j+1)) + (j:ℝ)/((j:ℝ)^970*(j+1)) := by
      refine add_le_add ?_ ?_
      · rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,
          show 979 = 9+970 by decide,pow_add,mul_comm ((j:ℝ)^970),← mul_assoc]
        exact mul_le_mul_of_nonneg_right h₁ (by positivity)
      rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,
        pow_succ (j:ℝ) 969,pow_succ ((j:ℝ)+1) 969,mul_assoc]
      exact (mul_le_mul_of_nonneg_right h₂ (show 0 ≤ (j:ℝ)*((j:ℝ)+1) by positivity)).trans_eq
        (mul_left_comm _ _ _)
    _ = _ := by rw [← add_div,add_comm (1:ℝ),← div_div,div_right_comm,div_self (by positivity)]
end Wide

end Mott.Scene
