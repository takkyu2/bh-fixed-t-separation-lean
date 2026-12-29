module

public import Sweep.RidgeBatch

/-! # Mesoscopic block and radius producing an inverse power of the time band -/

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

variable {q₃ : Axis → X → ℝ}

variable {k h H : ℕ} {e c B : ℝ}

def decayFactor (Q D : ℕ) :=
  2 * (2^32:ℝ)^2 * (514+2*2^32) * heatFactor Q + 1024 * 2^32 * spaceCost Q D

theorem decay_nonneg (Q D : ℕ) : 0 ≤ decayFactor Q D := by
  have h₁ := heatFactor_pos Q
  have := space_nonneg Q D
  unfold decayFactor
  positivity

theorem band_choice {z M F G : ℝ} (hz : 1 ≤ z) (hf : 0 ≤ F) :
    bandCost (M*z^32) (z^6) (z^18) (z^15) (z^17) (F/z^48) G ≤
      (2*M^2*(514+2*M)*F + 1024*M*G) * z^37 := by
  have hp : 0 < z := zero_lt_one.trans_le hz
  have he : bandCost (M*z^32) (z^6) (z^18) (z^15) (z^17) (F/z^48) G =
      2*M^2*F*z^28 + (2*M^2*(513+2*M)*F + 1024*M*G) * z^37 := by
    unfold bandCost blockCost
    field_simp
    ring
  rw [he]
  exact (add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz (by decide : 28 ≤ 37))
    (by positivity : 0 ≤ 2*M^2*F)) le_rfl).trans_eq (by ring)

theorem band_length {z n : ℕ} (hz : 1 ≤ z) (hn : z^32 ≤ n) :
    2*z^6 ≤ n+1 ∧ z^6 ≤ z^18 := by
  refine ⟨?_,pow_le_pow_right₀ hz (by decide)⟩
  have ht : (z^6)^2 ≤ n := by
    rw [← pow_mul]
    exact (pow_le_pow_right₀ hz (by decide : 6*2 ≤ 32)).trans hn
  have hu : 2*z^6 ≤ (z^6)^2+1 := by nlinarith [Nat.one_le_pow 6 z hz]
  omega

end Sweep.Chain
