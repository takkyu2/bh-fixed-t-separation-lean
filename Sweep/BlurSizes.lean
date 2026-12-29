module

public import Sweep.BlurCompare

/-! # Dimensionless scale inequalities for the current tests -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Scene
set_option synthInstance.maxSize 512


open Wind Wind.Resolvent Wind.Full Spatial Sweep.Chain Sweep.FilmEnergy
variable {L M m a C j k p b t D : ℕ} {w : ℝ}

set_option exponentiation.threshold 250000000000



def staging (t : ℕ) := t^250000000000
def depth (t : ℕ) := t^100000
def slack (t : ℕ) := t^200000

namespace Wide
variable (h : Wide p C m w 250000000000 t)
include h

theorem slack_grows : Wide p C m w 250000000000 (slack t) :=
  h.increase (Nat.le_self_pow (by decide : 200000 ≠ 0) _)

theorem slack_fits : (slack t)^100000 ≤ staging t := by
  unfold slack staging
  rw [← pow_mul]
  exact Nat.pow_le_pow_right h.pos (by decide)

theorem depth_fits (hl : staging t ≤ L) : (depth t)^1000 ≤ marks L := by
  apply below_marks
  unfold depth
  rw [← pow_mul,← pow_mul]
  exact (Nat.pow_le_pow_right h.pos (by decide : 100000*1000*2400 ≤ 250000000000)).trans hl

theorem size_fits (hb : b ≤ t^10000000) : b^2*t ≤ (depth t)^400 := by
  refine (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hb 2)).trans ?_
  rw [depth,← pow_mul,← pow_succ,← pow_mul]
  exact Nat.pow_le_pow_right h.pos (by decide)

theorem amount_fits (hb : b ≤ t^10000000) :
    ((depth t)^200)^2*(b^2*t) ≤ (slack t)^1000 := by
  refine (Nat.mul_le_mul_left _ (h.size_fits hb)).trans ?_
  rw [← pow_mul,← pow_add,depth,slack,← pow_mul,← pow_mul]
  exact Nat.pow_le_pow_right h.pos (by decide)

theorem radius_fits (hb : b ≤ t^10000000) :
    (depth t)^8000+5+9*b ≤ (slack t)^6006 := by
  have h₁ : 9*b ≤ t^10000002 := by
    have h₂ : 9 ≤ t^2 := (by have := h.base; nlinarith)
    exact (Nat.mul_le_mul h₂ hb).trans_eq (pow_add t 2 10000000).symm
  have ht := h.base
  have h₂ := ht.trans (Nat.le_self_pow (by decide : 800000000 ≠ 0) _)
  rw [depth,slack,← pow_mul,← pow_mul]
  refine (Bands.close_sum (show 2 ≤ t by omega)
    (Bands.close_sum (show 2 ≤ t by omega) le_rfl h₂) (h₁.trans
      (Nat.pow_le_pow_right h.pos (by decide : 10000002 ≤ 800000000+1)))).trans ?_
  exact Nat.pow_le_pow_right h.pos (by decide)

theorem large_stage : C ≤ staging t :=
  h.first.trans (Nat.le_self_pow (by decide : 250000000000 ≠ 0) _)

end Wide

end Mott.Scene
