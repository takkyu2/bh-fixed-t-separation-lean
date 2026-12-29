module

public import Sweep.RidgeNear

/-! # Far contributions controlled by separation and the spatial square function -/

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

variable {z : X} {c e : ℝ}

def farCost (s : X → Site L) (D : ℕ) (f : Site L → ℝ) (e : ℝ) (x y : X) :=
  (separation (s x) (s y):ℝ)^2 / e + 256*e*scoreAt s D f x y

omit [NeZero L] [Fintype X] [DecidableEq X] in
theorem far_nonnegative (s : X → Site L) (D : ℕ) (f : Site L → ℝ) (he : 0 < e) (x y : X) :
    0 ≤ farCost s D f e x y :=
  add_nonneg (by positivity) (mul_nonneg (by positivity) (score_pos _ _ _ _ _))

theorem Lift.far_residual (hf : Lift K q (location s i) L) (hk : Markov K)
    (hs : UnitRange K s) (hd : L ≤ 2^D) (f : Site L → ℝ) (hn : n ≤ R)
    (hxy : R < separation (s x) (s y)) (he : 0 < e) (z : X) :
    |residual K q s i f R n y x z| ≤ 2 * farCost s D f e x y * (n * (slow K ^ n) x z) := by
  have ht := score_pos s D f x y
  have hu := mul_nonneg (Nat.cast_nonneg n) ((hk.slow_markov.pow n).1 x z)
  by_cases hl : 16*separation (s x) (s y) ≤ L
  · rw [hf.adjust hk hs f (by omega) (by omega),abs_mul]
    refine mul_le_mul ?_ (hf.first_bound hk _ _ _) (abs_nonneg _)
      (mul_nonneg zero_le_two (far_nonnegative _ _ _ he _ _))
    refine (distance_young he (Nat.cast_nonneg (separation (s x) (s y))) ht
      ((slope_diff hd f (s x) (s y)).trans (mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_left (sq_nonneg _) (by norm_num)) ht))).trans ?_
    exact le_mul_of_one_le_left (far_nonnegative _ _ _ he _ _) one_le_two
  have h₁ : (L:ℝ)^2 ≤ 256 * (separation (s x) (s y):ℝ)^2 := by
    have h₂ : (L:ℝ) ≤ 16 * separation (s x) (s y) := by
      exact_mod_cast (show L ≤ 16*separation (s x) (s y) by omega)
    exact (pow_le_pow_left₀ (Nat.cast_nonneg _) h₂ 2).trans_eq (by ring)
  have hb := mul_le_mul_of_nonneg_right h₁ ht
  have hc := score_value s D f x y
  refine (hf.uncut hk hs _ _ _ _ _ _).trans (mul_le_mul_of_nonneg_right ?_ hu)
  rw [two_mul]
  exact add_le_add (distance_young he (Nat.cast_nonneg _) ht (hc.1.trans hb))
    (distance_young he (Nat.cast_nonneg _) ht (hc.2.trans hb))

end Sweep.Chain
