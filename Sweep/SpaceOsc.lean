module

public import Sweep.SpaceBall

/-! # Squared spatial oscillations summed over a torus neighborhood -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Sweep.Chain
set_option synthInstance.maxSize 512

open Current
open Mott (separation sep_triangle sep_symm sep_self)
variable {L R T : ℕ} [NeZero L] {a b c : Site L} {f : Site L → ℝ}

def osc (R : ℕ) (f : Site L → ℝ) (x : Site L) :=
  ∑ y ∈ near x R, (f x - f y)^2

omit [NeZero L] in
theorem osc_nonneg (R : ℕ) (f : Site L → ℝ) (x : Site L) : 0 ≤ osc R f x :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem osc_sum (hr : 0 < R) (f : Site L → ℝ) :
    ∑ x, osc R f x ≤ 125 * (R:ℝ)^5 * grid f := by
  conv_lhs => arg 2; ext x; rw [osc,near_sum]
  rw [sum_comm]
  have ht : ∀ y ∈ near (0 : Site L) R, ∑ x, (f x - f (x+y))^2 ≤ (R:ℝ)^2 * grid f := by
    intro y hy
    have hh := shift_energy f 0 y
    simp only [add_zero] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (in_near.mp hy)) _) (grid_pos f))
  refine (sum_le_sum ht).trans ?_
  rw [sum_const,nsmul_eq_mul]
  have hh : (#(near (0 : Site L) R):ℝ) ≤ (5 * (R:ℝ))^3 := by exact_mod_cast near_upper (0 : Site L) hr
  exact (mul_le_mul_of_nonneg_right hh (mul_nonneg (sq_nonneg _) (grid_pos f))).trans_eq (by ring)

omit [NeZero L] in
theorem osc_pair (f : Site L → ℝ) (hd : separation a b ≤ R) (U : ℕ) :
    (#(near a U):ℝ) * (f a - f b)^2 ≤ 2 * osc (U+R) f a + 2 * osc (U+R) f b := by
  have ha : near a U ⊆ near a (U+R) := fun _ hy =>
    in_near.mpr ((in_near.mp hy).trans (Nat.le_add_right _ _))
  have hb : near a U ⊆ near b (U+R) := by
    intro y hy
    have ht : separation b y ≤ separation b a + separation a y := sep_triangle _ _ _
    have h₁ : separation b a = separation a b := sep_symm _ _
    have h₂ := in_near.mp hy
    exact in_near.mpr (by omega)
  have hu (c : Site L) (h : near a U ⊆ near c (U+R)) :
      2 * ∑ y ∈ near a U, (f c - f y)^2 ≤ 2 * osc (U+R) f c :=
    mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg h
      fun _ _ _ => sq_nonneg _) (by norm_num)
  refine le_trans ?_ (add_le_add (hu _ ha) (hu _ hb))
  rw [← nsmul_eq_mul,← sum_const,mul_sum,mul_sum,← sum_add_distrib]
  exact sum_le_sum fun y _ => by linarith only [sq_nonneg (f a + f b - 2*f y)]

end Sweep.Chain
