module

public import Sweep.PieceActive

/-! # Cubic domination and absorption of the high density tail -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Wind.Resolvent
set_option synthInstance.maxSize 512


variable {η : ℝ} {X Y a b : ℕ}

theorem error_mono (h : X ≤ Y) (he : 0 < η) : errorCost η X ≤ errorCost η Y := by
  unfold errorCost
  gcongr

theorem error_cube (he : 0 < η) (X : ℕ) (ha : 1 ≤ a) :
    errorCost η (X*a) ≤ errorCost η X * (a:ℝ)^3 := by
  have hh : (1:ℝ) ≤ a := by exact_mod_cast ha
  have ha' : (a:ℝ) ≤ (a:ℝ)^2 := by nlinarith
  unfold errorCost
  rw [Nat.cast_mul]
  have h₁ : (↑X * (a:ℝ)) * (2 * (1 / η + 1) + 1) ≤
      (X * (2 * (1 / η + 1) + 1)) * (a:ℝ)^2 := by
    rw [mul_right_comm]; gcongr
  have h₂ : ↑X * (a:ℝ) * η + 1 ≤ (X*η+1) * a := by
    rw [mul_right_comm,add_mul,one_mul]
    exact add_le_add le_rfl hh
  refine le_trans (mul_le_mul (add_le_add h₁ le_rfl) h₂ (by positivity) (by positivity)) ?_
  exact le_of_eq (by ring)

def densityTail (b : ℕ) := 48000 * Real.exp (-(b:ℝ) / 20)

theorem densityTail_pos (b : ℕ) : 0 < densityTail b := by unfold densityTail; positivity

theorem cube_le_exp (h : b ≤ a) :
    (a:ℝ)^3 ≤ densityTail b * Real.exp ((a:ℝ)/10) := by
  have hm := Real.pow_div_factorial_le_exp ((a:ℝ)/20) (by positivity) 3
  norm_num [Nat.factorial] at hm
  rw [densityTail,mul_assoc,← Real.exp_add]
  have ha : (a:ℝ)/20 ≤ -(b:ℝ)/20 + a/10 := by linarith [Nat.cast_le (α := ℝ) |>.mpr h]
  linarith only [hm,Real.exp_le_exp.mpr ha]

end Mott.Wind.Resolvent
