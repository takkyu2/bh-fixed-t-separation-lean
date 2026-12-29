module

public import Sweep.GrainWeak

/-! # Continuous barriers for cuts of the triangular winding density -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Sweep.Grains
set_option synthInstance.maxSize 512

variable {L n : ℕ} {v g t κ a b ρ ε : ℝ} {φ ψ : ℝ → ℝ} {i : Axis}

open Mott.Wind.Resolvent Mott.Scene.Trial
open MeasureTheory


open Length (ramp ramp_cont ramp_unit below above)

def profile (t κ ρ : ℝ) := κ * (max (1-ρ/t) 0)^2

theorem profile_cont (t κ : ℝ) : Continuous (profile t κ) := by unfold profile; fun_prop

theorem profile_zero (t κ : ℝ) : profile t κ 0 = κ := by simp [profile]

theorem triangle (a κ : ℝ) :
    2*κ * (∫ x in a..(1:ℝ), 1-x) = κ*(1-a)^2 := by
  have he : (∫ x in a..(1:ℝ), x) = (1-a^2)/2 := by
    rw [integral_id]
    ring
  have hh : Continuous (fun x : ℝ => x) := continuous_id
  rw [intervalIntegral.integral_sub (intervalIntegrable_const (c:=(1:ℝ)))
    (hh.intervalIntegrable ..),intervalIntegral.integral_const,smul_eq_mul,he]
  ring

theorem shape_nn (t a b : ℝ) {x : ℝ} (hx : x ≤ 1) :
    0 ≤ shape t (ramp a b) x := mul_nonneg (sub_nonneg.mpr hx) (ramp_unit ..).1

theorem ramp_low (ht : 0 < t) (hk : 0 ≤ κ) (ha : 0 ≤ a) (hab : a < b) :
    profile t κ b ≤ limit t κ (ramp a b) := by
  have hh := (cont t (ramp_cont a b)).intervalIntegrable (μ:=volume)
  have hb := div_nonneg (ha.trans hab.le) ht.le
  rw [profile,limit]
  rcases le_total (b/t) 1 with hu|hu
  · rw [max_eq_left (sub_nonneg.mpr hu),← triangle,
      ← intervalIntegral.integral_add_adjacent_intervals (hh 0 (b/t)) (hh (b/t) 1)]
    have he : Set.EqOn (shape t (ramp a b)) (fun x => 1-x) (Set.uIcc (b/t) 1) := by
      rw [Set.uIcc_of_le hu]
      intro x hx
      rw [shape,above hab ((div_le_iff₀' ht).mp hx.1),mul_one]
    rw [intervalIntegral.integral_congr he]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left
      (intervalIntegral.integral_nonneg hb (fun x hx => shape_nn t a b (hx.2.trans hu))))
        (by positivity)
  rw [max_eq_right (sub_nonpos.mpr hu),zero_pow (by decide : 2 ≠ 0),mul_zero]
  exact mul_nonneg (by positivity) (intervalIntegral.integral_nonneg zero_le_one
    fun x hx => shape_nn t a b hx.2)

theorem ramp_high (ht : 0 < t) (hk : 0 ≤ κ) (ha : 0 ≤ a) (hab : a < b) :
    limit t κ (ramp a b) ≤ profile t κ a := by
  let c := min (a/t) 1
  have hc : 0 ≤ c := le_min (div_nonneg ha ht.le) zero_le_one
  have hd : c ≤ 1 := min_le_right ..
  have he : Set.EqOn (shape t (ramp a b)) (fun _ => 0) (Set.uIcc 0 c) := by
    rw [Set.uIcc_of_le hc]
    intro x hx
    rw [shape,below hab ((le_div_iff₀' ht).mp (hx.2.trans (min_le_left ..))),mul_zero]
  have hh := (cont t (ramp_cont a b)).intervalIntegrable (μ:=volume)
  rw [limit,← intervalIntegral.integral_add_adjacent_intervals (hh 0 c) (hh c 1),
    intervalIntegral.integral_congr he,intervalIntegral.integral_zero,zero_add]
  have heq : 1-c = max (1-a/t) 0 := by
    unfold c
    rcases le_total (a/t) 1 with h|h
    · rw [min_eq_left h,max_eq_left (sub_nonneg.mpr h)]
    rw [min_eq_right h,max_eq_right (sub_nonpos.mpr h),sub_self]
  rw [profile,← heq,← triangle]
  have hh' : Continuous (fun x : ℝ => 1-x) := by fun_prop
  exact mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on hd (hh c 1)
    (hh'.intervalIntegrable ..) (fun x hx => mul_le_of_le_one_right
      (sub_nonneg.mpr hx.2) (ramp_unit ..).2)) (by positivity)

end Sweep.Grains
