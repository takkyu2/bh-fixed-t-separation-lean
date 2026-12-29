module

public import Sweep.RidgeSlope

/-! # A single square function for all separations including wrapping pairs -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Sweep.Chain
set_option synthInstance.maxSize 512

open Current
open Mott (separation sep_triangle sep_symm sep_self)
variable {L R T : ℕ} [NeZero L] {a b c : Site L} {f : Site L → ℝ}

variable {D : ℕ}

omit [NeZero L] in
theorem reach_axis (a b : Site L) : separation a b ≤ 3*L := by
  have hh (i : Axis) : Mott.ringSep (a i) (b i) ≤ L := by
    unfold Mott.ringSep
    omega
  exact (sum_le_sum fun i _ => hh i).trans (by simp [Axis])

theorem scale_interval {d : ℕ} (hd : 1 ≤ d) (hu : d ≤ 2^D) :
    ∃ i ≤ D, d ≤ 2^i ∧ 2^i ≤ 2*d := by
  induction D with
  | zero => exact ⟨0,le_rfl,hu,by norm_num; omega⟩
  | succ D ih =>
    by_cases h : d ≤ 2^D
    · obtain ⟨i,hi,hj⟩ := ih h
      exact ⟨i,by omega,hj⟩
    exact ⟨D+1,le_rfl,hu,by rw [pow_succ]; omega⟩

omit [NeZero L] in
theorem slope_scale (f : Site L → ℝ) (x : Site L) {i d : ℕ}
    (hi : i ≤ D+2) (hu : 2^i ≤ 2*d) : charge (2^i) f x ≤ (d:ℝ)^2 * slope D f x := by
  have ht (j : ℕ) : 0 ≤ 4 * charge (2^j) f x / ((2:ℝ)^j)^2 := by
    have := charge_pos (2^j) f x
    positivity
  have hh := (single_le_sum (f := fun j => 4 * charge (2^j) f x / ((2:ℝ)^j)^2)
    (fun j _ => ht j) (mem_range.mpr (show i < D+3 by omega))).trans
      (show _ ≤ slope D f x from le_add_of_nonneg_left (by positivity))
  rw [div_le_iff₀ (by positivity)] at hh
  have hw : ((2:ℝ)^i)^2 ≤ (2*d:ℝ)^2 := pow_le_pow_left₀ (by positivity) (by exact_mod_cast hu) _
  linarith only [hh,mul_le_mul_of_nonneg_left hw (slope_pos D f x)]

theorem slope_diff (hd : L ≤ 2^D) (f : Site L → ℝ) (a b : Site L) :
    (f a - f b)^2 ≤ (separation a b:ℝ)^2 * (slope D f a + slope D f b) := by
  by_cases ha : a = b
  · subst a
    rw [sub_self,zero_pow (by decide : 2 ≠ 0)]
    exact mul_nonneg (sq_nonneg _) (add_nonneg (slope_pos _ _ _) (slope_pos _ _ _))
  have hu : separation a b ≤ 2^(D+2) := (reach_axis a b).trans (by rw [pow_add]; omega)
  obtain ⟨i,hi,h₁,h₂⟩ := scale_interval (Nat.pos_of_ne_zero (mt Mott.sep_zero_iff.mp ha)) hu
  rw [mul_add]
  exact (local_diff f (by positivity : 0 < 2^i) h₁).trans
    (add_le_add (slope_scale f a hi h₂) (slope_scale f b hi h₂))

end Sweep.Chain
