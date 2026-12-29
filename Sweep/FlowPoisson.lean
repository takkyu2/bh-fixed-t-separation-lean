module

public import Sweep.FlowGradient

/-! # Solving the divergence equation for an arbitrary charge with its mean removed -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep.Current

open Bose ComplexConjugate
variable {L : ℕ} [NeZero L] {k l x y : Site L} {R : ℝ}


theorem gap_lower (hk : k ≠ 0) : (1/(L:ℝ))^2 ≤ gap k := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hk
  have hh : 0 < (k i).val := Fin.pos_iff_ne_zero.mpr hi
  have hu : 1 ≤ radius (k i) := by unfold radius; omega
  have hw : (1:ℝ) ≤ radius (k i) := by exact_mod_cast hu
  refine (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hw
    (side_pos L).le) 2).trans ((angle_lower _).trans ?_)
  exact single_le_sum (f := fun j => bandEnergy (angle (k j)))
    (fun _ _ => band_nonneg _) (mem_univ i)

theorem gap_strict (hk : k ≠ 0) : 0 < gap k := by
  have := side_pos L
  exact lt_of_lt_of_le (by positivity) (gap_lower hk)

theorem inv_gap_green (k : Site L) : (gap k)⁻¹ ≤ 2 * green k := by
  by_cases h : k = 0
  · subst k
    have : gap (0:Site L) = 0 := by simp [gap,angle]
    rw [this,_root_.inv_zero]
    exact mul_nonneg zero_le_two (green_pos _).le
  rw [green,← div_eq_mul_inv,← one_div,div_le_div_iff₀ (gap_strict h) (mass_pos k),delta]
  linarith only [gap_lower h]

def potential (f : Site L → ℂ) :=
  synthesize fun k => ((gap k:ℂ))⁻¹ * spectrum f k

def transport (f : Site L → ℂ) := gradient (potential f)

def mean (f : Site L → ℂ) := (∑ x, f x) / ((L^3:ℕ):ℂ)

theorem transported (f : Site L → ℂ) (x : Site L) :
    divergence (transport f) x = f x - mean f := by
  have he (k : Site L) : spectrum (divergence (transport f)) k =
      spectrum f k - if k = 0 then spectrum f k else 0 := by
    rw [transport,laplace_symbol,potential,reconstruct]
    by_cases h : k = 0
    · subst k; simp [gap,angle]
    rw [ite_eq_right h,sub_zero,mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr (gap_strict h).ne')]
  have hu := congrFun (invert (divergence (transport f))) x
  rw [← hu,synthesize]
  simp only [he,mul_sub,mul_ite,mul_zero,sum_sub_distrib,sum_ite_eq',mem_univ,ite_true,
    wave_zero,map_one,one_mul,sub_div]
  have hh : spectrum f 0 = ∑ y, f y := by simp [spectrum,wave_zero]
  rw [hh]
  exact congrArg (· - mean f) (congrFun (invert f) x)

end Sweep.Current
