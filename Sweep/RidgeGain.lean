module

public import Sweep.RidgeVector

/-! # A polynomial numerator independent of the spatial splitting parameter -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Sweep.Chain
set_option synthInstance.maxSize 512

variable {X : Type} [Fintype X] {K A : Matrix X X ℝ}
  {x y : X} {u v : X → ℝ} {n m j : ℕ}

variable {L Q : ℕ} [NeZero L] {s : X → Site L} {b : Site L → X}

open Current
open Mott (separation sep_triangle sep_symm sep_self ringSep ringSep_triangle)
variable {R D t l r : ℕ} {i : Axis} {q : X → ℝ} {v₀ : Site L → ℝ}

variable [DecidableEq X]

variable {q₃ : Axis → X → ℝ} {S : Finset ℕ} {z : ℕ} {d : ℝ} {M : Matrix X X ℝ}

def background (Q D z : ℕ) :=
  3 * (traceBase Q D 1 z + traceSmall Q D 1 1 * ((1+3*travelFactor Q)*Q))

def coefficient (Q D : ℕ) := 3 * traceSmall Q D 1 1 * travelFactor Q

theorem travel_pos (Q : ℕ) : 0 ≤ travelFactor Q := by unfold travelFactor; positivity

theorem background_pos (Q D z : ℕ) : 0 ≤ background Q D z := by
  have := base_nonneg Q D 1 z
  have hs := small_nonneg Q D 1 1
  have ht := travel_pos Q
  unfold background
  positivity

theorem coefficient_pos (Q D : ℕ) : 0 ≤ coefficient Q D :=
  mul_nonneg (mul_nonneg (by norm_num) (small_nonneg _ _ _ _)) (travel_pos Q)

omit [NeZero L] in
theorem trace_gain (Q D : ℕ) (hz : 1 ≤ z) (hl : z^32 ≤ L) :
    traceSmall Q D L z * z ≤ traceSmall Q D 1 1 := by
  have ht : z ≤ L := (le_self_pow₀ hz (by decide : (32:ℕ) ≠ 0)).trans hl
  have ha : (1:ℝ) ≤ z := by exact_mod_cast hz
  have hv : (0:ℝ) < z := zero_lt_one.trans_le ha
  have hb : (z:ℝ) ≤ L := by exact_mod_cast ht
  have hp : 0 ≤ traceCost Q 1 := by unfold traceCost; positivity
  have hw : traceCost Q L * z ≤ traceCost Q 1 := by
    have hh : traceCost Q L = traceCost Q 1 / L := by simp [traceCost]
    rw [hh,div_mul_eq_mul_div,div_le_iff₀ (hv.trans_le hb)]
    exact mul_le_mul_of_nonneg_left hb hp
  have he : balance Q D z * z ≤ balance Q D 1 := by
    have hh : balance Q D z * z = balance Q D 1 / z := by
      unfold balance decay
      rw [Nat.cast_one]
      field_simp
    rw [hh]
    exact div_le_self (by unfold balance multiplier; positivity) ha
  unfold traceSmall
  linarith only [hw,he]

end Sweep.Chain
