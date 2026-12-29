module

public import Sweep.WickPower

/-! # Grouping dyadic levels for the weighted current estimate -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Scene
set_option synthInstance.maxSize 512


open Wind Wind.Resolvent Wind.Full Spatial Sweep.Chain Sweep.FilmEnergy
variable {L M m a C j k p b t D : ℕ} {w : ℝ}

set_option exponentiation.threshold 250000000000


variable {e l : ℕ}


def groupSize := 20000000
def levelGain (l : ℕ) := 2^(l/groupSize)
def horizon (j l : ℕ) := max j (levelGain l)
def orderNeeded := 80000004

theorem level_pos (l : ℕ) : 1 ≤ levelGain l :=
  Nat.one_le_pow _ _ (by decide)

theorem horizon_pos (hj : 1 ≤ j) (l : ℕ) : 1 ≤ horizon j l :=
  hj.trans (le_max_left _ _)

theorem level_upper (l : ℕ) : levelGain l ^ 20000000 ≤ 2^l := by
  unfold levelGain
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self _ groupSize)

theorem level_lower (hj : 2 ≤ j) (l : ℕ) : 2^l ≤ horizon j l ^ 40000000 := by
  have hh : 2 ≤ horizon j l := hj.trans (le_max_left _ _)
  have hd := Nat.mod_lt l (by decide : 0 < groupSize)
  have he := Nat.mod_add_div l groupSize
  have hw : 2^l ≤ (levelGain l * 2)^20000000 := by
    unfold levelGain
    rw [← pow_succ,← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by unfold groupSize at *; omega)
  refine hw.trans ((Nat.pow_le_pow_left (Nat.mul_le_mul
    (show levelGain l ≤ horizon j l from le_max_right _ _) hh) _).trans_eq ?_)
  rw [← pow_two,← pow_mul]

theorem horizon_width (hj : 2 ≤ j) (l : ℕ) :
    (2^l)^2*(horizon j l)^2 ≤ ((horizon j l)^2)^40000001 := by
  refine (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (level_lower hj l) 2)).trans_eq ?_
  rw [← pow_mul,← pow_add,← pow_mul]

private theorem two_squares (x y : ℝ) : x^2*y ≤ x^4+y^2 := by
  linarith only [sq_nonneg (x^2-y),sq_nonneg (x^2),sq_nonneg y]

private theorem absorb_order {x w y : ℝ} (hw : 0 ≤ w)
    (hy : y ≤ w^40000001) : x^2 * w * y ≤ x^4 + w^orderNeeded := by
  refine (mul_le_mul_of_nonneg_left hy (by positivity)).trans ?_
  rw [mul_assoc,← pow_succ',show orderNeeded = 40000002*2 by rfl,pow_mul]
  exact two_squares _ _

theorem weighted_width {x w : ℝ} (hj : 2 ≤ j) (l : ℕ) (hw : 0 ≤ w) :
    x^2*w*(((2^l:ℕ):ℝ)^2*(horizon j l:ℝ)^2) ≤
    x^2*(((2^l:ℕ):ℝ)^2*(horizon j l:ℝ)^4) + (x^4 + w^orderNeeded) := by
  rcases le_total w ((horizon j l:ℝ)^2) with h|h
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (sq_nonneg _))
      (by positivity)).trans_eq ?_
    ring
  refine le_add_of_nonneg_of_le (by positivity) ?_
  exact absorb_order hw
    ((show ((2^l:ℕ):ℝ)^2*(horizon j l:ℝ)^2 ≤ ((horizon j l:ℝ)^2)^40000001
      from by exact_mod_cast horizon_width hj l).trans (pow_le_pow_left₀ (by positivity) h _))

end Mott.Scene
