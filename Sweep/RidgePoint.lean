module

public import Sweep.RidgePeak

/-! # Pointwise spatial bounds with summable site costs -/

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

def slopeAt (s : X → Site L) (D : ℕ) (f : Site L → ℝ) (x : X) :=
  slope D f (s x)

def scoreAt (s : X → Site L) (D : ℕ) (f : Site L → ℝ) (x y : X) :=
  slopeAt s D f x + slopeAt s D f y

def ridge (s : X → Site L) (D : ℕ) (f : Site L → ℝ) (x : X) := 1 + slopeAt s D f x

omit [Fintype X] [NeZero L] in
theorem score_pos (s : X → Site L) (D : ℕ) (f : Site L → ℝ) (x y : X) :
    0 ≤ scoreAt s D f x y := add_nonneg (slope_pos _ _ _) (slope_pos _ _ _)

omit [Fintype X] [NeZero L] in
theorem ridge_pos (s : X → Site L) (D : ℕ) (f : Site L → ℝ) (x : X) :
    0 ≤ ridge s D f x := add_nonneg zero_le_one (slope_pos _ _ _)

omit [Fintype X] in
theorem slope_move (s : X → Site L) (hd : L ≤ 2^D) (f : Site L → ℝ)
    (x y : X) (he : separation (s x) (s y) ≤ 1) :
    |f (s x)-f (s y)| ≤ ridge s D f x + ridge s D f y := by
  have ht : (f (s x)-f (s y))^2 ≤ 1 * scoreAt s D f x y :=
    (slope_diff hd f (s x) (s y)).trans (mul_le_mul_of_nonneg_right
      (by exact_mod_cast (show separation (s x) (s y) ^ 2 ≤ 1 from
        by simpa using Nat.pow_le_pow_left he 2)) (score_pos _ _ _ _ _))
  have hp := sq_nonneg (|f (s x)-f (s y)|-1)
  rw [sub_sq,sq_abs] at hp
  unfold ridge
  unfold scoreAt at ht
  linarith only [ht,hp,sq_nonneg (f (s x)-f (s y))]

omit [Fintype X] in
theorem score_value (s : X → Site L) (D : ℕ) (f : Site L → ℝ) (x y : X) :
    (f (s x))^2 ≤ (L:ℝ)^2 * scoreAt s D f x y ∧
      (f (s y))^2 ≤ (L:ℝ)^2 * scoreAt s D f x y :=
  ⟨(slope_value D f _).trans (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (slope_pos _ _ _)) (sq_nonneg _)),
    (slope_value D f _).trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (slope_pos _ _ _)) (sq_nonneg _))⟩

end Sweep.Chain
