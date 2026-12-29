module

public import Sweep.Sieve

/-! # A cubic torus heat-trace estimate with the full three-dimensional scale -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep.Current

open Bose
variable {L n : ℕ} [NeZero L] {R v g : ℝ} {k l : Site L}


theorem side_pos (L : ℕ) [NeZero L] : 0 < (L:ℝ) := Nat.cast_pos.mpr (NeZero.pos L)

def delta (k : Site L) := (1/(L:ℝ))^2 + gap k

def green (k : Site L) := (delta k)⁻¹

def low (L : ℕ) (R : ℝ) := univ.filter fun k : Site L => R^2 * delta k ≤ 1

theorem mass_pos (k : Site L) : 0 < delta k := by
  have := side_pos L
  exact add_pos_of_pos_of_nonneg (by positivity) (gap_nn _)

theorem green_pos (k : Site L) : 0 < green k := inv_pos.mpr (mass_pos _)

theorem heat_cube (L : ℕ) [NeZero L] (hr : 0 < R) (j : ℕ) :
    q (mode (L := L) (R^2)) j ≤ 1000 * ((L:ℝ)/R)^3 * sieve j := by
  have ht : 0 < R^2 * ((j:ℝ)+1) := by positivity
  rw [q,cube_trace]
  refine (peak_power (NeZero.pos L) ht).trans_eq ?_
  rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hr.le,sieve,div_pow,mul_pow,
    pow_succ (Real.sqrt _),Real.sq_sqrt (by positivity)]
  field_simp

def thermal (R : ℝ) (k : Site L) := Real.exp (-(R^2) * delta k)

omit [NeZero L] in
theorem thermal_pos (R : ℝ) (k : Site L) : 0 < thermal R k := Real.exp_pos _

theorem thermal_lt (hr : 0 < R) (k : Site L) : thermal R k < 1 :=
  Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (by exact neg_neg_of_pos (by positivity))
    (mass_pos _))

theorem thermal_tr (L : ℕ) [NeZero L] (hr : 0 < R) (j : ℕ) :
    ∑ k : Site L, thermal R k ^ (j+1) ≤
      thermal R (0:Site L) ^ (j+1) + 1000 * ((L:ℝ)/R)^3 * sieve j := by
  refine le_trans ?_ (add_le_add_right (heat_cube L hr j) _)
  rw [← add_sum_erase _ _ (mem_univ (0:Site L)),q,powers,
    ← add_sum_erase _ (fun k : Site L => mode (R^2) k^(j+1)) (mem_univ (0:Site L)),
    mode_none,one_pow,add_sub_cancel_left]
  refine add_le_add_right (sum_le_sum fun k _ => ?_) _
  exact pow_le_pow_left₀ (thermal_pos _ _).le (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left (le_add_of_nonneg_left (sq_nonneg _)) (neg_nonpos.mpr (sq_nonneg _)))) _

end Sweep.Current
