module

public import Sweep.BlurSymbol

/-! # One derivative of smoothing at all frequencies and three at high frequencies -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Spatial
set_option synthInstance.maxSize 512


open Sweep.Current Sweep.Bose ComplexConjugate
variable {L a : ℕ} [NeZero L] [NeZero a] {x y k : Site L} {R : ℝ}


theorem symbol_green (ha : a ≤ L) (k : Site L) :
    (a:ℝ)^2 * ‖boxSymbol a k‖^2 ≤ 13 * green k := by
  have h₁ : (1/(L:ℝ))^2 * ((a:ℝ)^2 * ‖boxSymbol a k‖^2) ≤ 1 := by
    have he : 1/(L:ℝ) * a ≤ 1 := by
      rw [one_div,inv_mul_le_iff₀ (side_pos L),mul_one]
      exact Nat.cast_le.mpr ha
    rw [← mul_assoc,← mul_pow,← mul_pow]
    exact pow_le_one₀ (by positivity) ((mul_le_of_le_one_right (by positivity) (box_abs _ _)).trans he)
  have h₂ : gap k * ((a:ℝ)^2 * ‖boxSymbol a k‖^2) ≤ 12 := by
    rw [← step_square,sum_mul]
    refine le_trans (b := ∑ _i : Axis, (2:ℝ)^2) (sum_le_sum fun i _ => ?_) (by norm_num [Axis])
    rw [mul_left_comm,← mul_pow,← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (symbol_step ha _ _) _
  rw [green,← div_eq_mul_inv,le_div_iff₀ (mass_pos _),mul_comm,delta,add_mul]
  linarith only [h₁,h₂]

theorem high_green (hk : k ∈ (low L R)ᶜ) : green k ≤ R^2 := by
  rw [green,inv_le_iff_one_le_mul₀ (mass_pos _)]
  exact le_of_not_ge (fun he => (mem_compl.mp hk) (mem_filter.mpr ⟨mem_univ _,he⟩))

theorem symbol_high (ha : a ≤ L) (hR : R^2 ≤ a) (hk : k ∈ (low L R)ᶜ) :
    (a:ℝ)^2 * ‖boxSymbol a k‖^6 ≤ 2197/a := by
  have hp : (0:ℝ) < a := by exact_mod_cast NeZero.pos a
  have ht : (a:ℝ)*‖boxSymbol a k‖^2 ≤ 13 := by
    apply le_of_mul_le_mul_right _ hp
    rw [mul_right_comm,← pow_two]
    exact (symbol_green ha k).trans (mul_le_mul_of_nonneg_left
      ((high_green hk).trans hR) (by norm_num))
  rw [le_div_iff₀ hp,mul_right_comm,← pow_succ,show 6 = 2*3 by decide,pow_mul,← mul_pow]
  exact (pow_le_pow_left₀ (by positivity) ht _).trans (by norm_num)

end Mott.Spatial
