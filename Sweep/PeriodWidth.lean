module

public import Sweep.PeriodCross

/-! # The two adjacent period cutoffs fit on the same auxiliary torus -/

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


theorem next_le : j+1 ≤ j^2 := by
  have := h.base
  nlinarith

theorem reading : (j+1)^8000+5 ≤ j^(4*6006) := by
  have h₁ := Nat.pow_le_pow_left h.next_le 8000
  rw [← pow_mul] at h₁
  have h₂ := h.base.trans (Nat.le_self_pow (by decide : 2*8000 ≠ 0) j)
  exact (Bands.close_sum (le_trans (by decide) h.base) h₁ h₂).trans
    (Nat.pow_le_pow_right h.pos (by decide))

theorem more_marks : (j+1)^1000 ≤ marks (j^5000000) := by
  refine below_marks ?_
  refine (Nat.pow_le_pow_left (Nat.pow_le_pow_left h.next_le _) _).trans ?_
  rw [← pow_mul,← pow_mul]
  exact Nat.pow_le_pow_right h.pos (by decide)

theorem succ_marks (hl : j^5000000 ≤ L) : (j+1)^1000 ≤ marks L :=
  below_marks ((Nat.pow_le_pow_left h.more_marks 2400).trans ((marks_side _).trans hl))

theorem available (h₁ : j ≤ L) (h₂ : j ≤ (Nat.log 2 L)^a) : j^5000000 ≤ L :=
  (Nat.pow_le_pow_left h₂ _).trans (h.small L h₁)

theorem cast_base : (5:ℝ) ≤ j := by exact_mod_cast h.base

theorem cast_one : (1:ℝ) ≤ j := by linarith only [h.cast_base]

theorem cast_pos : (0:ℝ) < j := by linarith only [h.cast_base]

end Wide

end Mott.Scene
