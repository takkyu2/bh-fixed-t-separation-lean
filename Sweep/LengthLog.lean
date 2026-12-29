module

public import Sweep.LengthUniform

/-! # Logarithmic bounds for continuous cycle-counting tests -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep

variable {L n : ℕ} {v g : ℝ}


open PD3 MeasureTheory

namespace Length
variable {a b c x θ ε : ℝ} {k : ℕ} {φ ψ : ℝ → ℝ}

def smooth (a b x : ℝ) := ramp a b x * (max a x)⁻¹

def readout (a x : ℝ) := if a < x then x⁻¹ else 0

theorem smooth_cont (ha : 0 < a) (b : ℝ) : Continuous (smooth a b) :=
  (ramp_cont a b).mul ((continuous_const.max continuous_id).inv₀ fun x =>
    (ha.trans_le (le_max_left a x)).ne')

theorem smooth_pos (ha : 0 < a) (b x : ℝ) : 0 ≤ smooth a b x :=
  mul_nonneg (ramp_unit _ _ _).1 (inv_nonneg.mpr (ha.le.trans (le_max_left a x)))

theorem smooth_between (ha : 0 < a) (hab : a < b) (x : ℝ) :
    readout b x ≤ smooth a b x ∧ smooth a b x ≤ readout a x := by
  have hh := smooth_pos ha b x
  unfold readout smooth
  split
  next hx =>
    rw [above hab hx.le,one_mul,max_eq_right (hab.trans hx).le,ite_eq_left (hab.trans hx)]
    exact ⟨le_rfl,le_rfl⟩
  refine ⟨hh,?_⟩
  split
  next hx =>
    rw [max_eq_right hx.le]
    exact mul_le_of_le_one_left (inv_nonneg.mpr (ha.trans hx).le) (ramp_unit _ _ _).2
  next hx => rw [below hab (le_of_not_gt hx),zero_mul]

theorem integral_extend (ha : 0 < a) (ht : a ≤ θ) :
    (∫ x in a..θ, (max a x)⁻¹) = Real.log θ - Real.log a := by
  have h : Set.EqOn (fun x => (max a x)⁻¹) (fun x => x⁻¹) (Set.uIcc a θ) := by
    rw [Set.uIcc_of_le ht]; exact fun x hx => by simp [max_eq_right hx.1]
  rw [intervalIntegral.integral_congr h,integral_inv,Real.log_div (ha.trans_le ht).ne' ha.ne']
  rw [Set.uIcc_of_le ht]
  exact fun hh => ha.not_ge hh.1

theorem log_bounds (ha : 0 < a) (hab : a < b) (ht : b ≤ θ) :
    Real.log θ - Real.log b ≤ target θ (smooth a b) ∧
    target θ (smooth a b) ≤ Real.log θ - Real.log a := by
  have hc := (smooth_cont ha b).intervalIntegrable (μ := volume)
  have hi (x : ℝ) :
      target θ (smooth a b) = (∫ y in (0:ℝ)..x, smooth a b y) + ∫ y in x..θ, smooth a b y := by
    have h0 : smooth a b 0 = 0 := by rw [smooth,below hab ha.le,zero_mul]
    rw [target,h0,mul_zero,zero_add,intervalIntegral.integral_add_adjacent_intervals (hc 0 x) (hc x θ)]
  constructor
  · have he : Set.EqOn (smooth a b) (fun x => (max b x)⁻¹) (Set.uIcc b θ) := by
      rw [Set.uIcc_of_le ht]
      exact fun x hx => by dsimp only; rw [smooth,above hab hx.1,one_mul,max_eq_right (hab.le.trans hx.1),
        max_eq_right hx.1]
    rw [hi b,intervalIntegral.integral_congr he,integral_extend (ha.trans hab) ht]
    exact le_add_of_nonneg_left (intervalIntegral.integral_nonneg (ha.trans hab).le
      fun y _ => smooth_pos ha _ _)
  have he : Set.EqOn (smooth a b) (fun _ => 0) (Set.uIcc 0 a) := by
    rw [Set.uIcc_of_le ha.le]
    exact fun x hx => by rw [smooth,below hab hx.2,zero_mul]
  rw [hi a,intervalIntegral.integral_congr he,intervalIntegral.integral_zero,zero_add,
    ← integral_extend ha (hab.le.trans ht)]
  have hs : Continuous (fun x => (max a x)⁻¹) :=
    (continuous_const.max continuous_id).inv₀ fun x => (ha.trans_le (le_max_left a x)).ne'
  exact intervalIntegral.integral_mono_on (hab.le.trans ht) (hc a θ) (hs.intervalIntegrable _ _)
    fun x _ => mul_le_of_le_one_left (inv_nonneg.mpr (ha.le.trans (le_max_left a x)))
      (ramp_unit _ _ _).2

end Length

end Sweep
