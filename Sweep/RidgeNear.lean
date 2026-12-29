module

public import Sweep.RidgeCut

/-! # Near contributions controlled by the open displacement second moment -/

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

theorem Lift.near_residual (hf : Lift K q (location s i) L) (hk : Markov K)
    (hs : UnitRange K s) (hd : L ≤ 2^D) (f : Site L → ℝ) (hn : n ≤ R)
    (hxy : separation (s x) (s y) ≤ R) (hc : 0 < c) (z : X) :
    |residual K q s i f R n y x z| ≤ c * walk K q n x z (fun t => t^2) +
      (256*R^2/c) * scoreAt s D f x y * (slow K ^ n) x z := by
  have ht := score_pos s D f x y
  have hu (v : ℝ) (hv : v^2 ≤ 256*(R:ℝ)^2 * scoreAt s D f x y) :
      |v * first K q n x z| ≤ c * walk K q n x z (fun t => t^2) +
        (256*R^2/c) * scoreAt s D f x y * (slow K ^ n) x z := by
    refine (step_young hk hc _ _ _ _).trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right ?_ ((hk.slow_markov.pow n).1 _ _)))
    exact (div_le_div_of_nonneg_right hv hc.le).trans_eq (by ring)
  by_cases hr : 16*R ≤ L
  · rw [hf.adjust hk hs f hr (by omega)]
    refine hu _ ((slope_diff hd f (s x) (s y)).trans (mul_le_mul_of_nonneg_right ?_ ht))
    exact (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hxy) 2).trans
      (le_mul_of_one_le_left (by positivity) (by norm_num))
  simp only [residual,originGauge,ite_eq_right hr,sub_zero,zero_mul]
  have he : (L:ℝ)^2 ≤ 256*(R:ℝ)^2 :=
    (pow_le_pow_left₀ (Nat.cast_nonneg _)
      (by exact_mod_cast (show L ≤ 16*R by omega) : (L:ℝ) ≤ 16*R) 2).trans_eq (by ring)
  exact hu _ ((score_value s D f x y).1.trans (mul_le_mul_of_nonneg_right he ht))

end Sweep.Chain
