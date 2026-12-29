module

public import Sweep.LengthTest

/-! # Bounding a sharp cut by continuous tests -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep

variable {L n : ℕ} {v g : ℝ}


open PD3 MeasureTheory

namespace Length
variable {a b c x θ ε : ℝ} {k : ℕ} {φ ψ : ℝ → ℝ}

def ramp (a b x : ℝ) := min 1 (max 0 ((x-a)/(b-a)))

theorem ramp_unit (a b x : ℝ) : ramp a b x ∈ Set.Icc (0:ℝ) 1 :=
  ⟨le_min zero_le_one (le_max_left ..),min_le_left ..⟩

theorem ramp_cont (a b : ℝ) : Continuous (ramp a b) := by unfold ramp; fun_prop

theorem below (hab : a < b) (hx : x ≤ a) : ramp a b x = 0 := by
  rw [ramp,max_eq_left (div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr hx) (sub_nonneg.mpr hab.le)),min_eq_right zero_le_one]

theorem above (hab : a < b) (hx : b ≤ x) : ramp a b x = 1 := by
  exact min_eq_left (le_max_of_le_right ((le_div_iff₀ (sub_pos.mpr hab)).mpr (by linarith)))

theorem ramp_lower (ha : 0 ≤ a) (hab : a < b) (ht : b ≤ θ) :
    θ-b ≤ target θ (ramp a b) := by
  have h := (ramp_cont a b).intervalIntegrable (μ := volume)
  rw [target,below hab ha,mul_zero,zero_add,
    ← intervalIntegral.integral_add_adjacent_intervals (h 0 b) (h b θ)]
  have hi : (∫ x in b..θ, ramp a b x) = θ-b := by
    have he : Set.EqOn (ramp a b) (fun _ => 1) (Set.uIcc b θ) := by
      rw [Set.uIcc_of_le ht]; exact fun x hx => above hab hx.1
    rw [intervalIntegral.integral_congr he,intervalIntegral.integral_const,smul_eq_mul,mul_one]
  rw [hi]
  exact le_add_of_nonneg_left (intervalIntegral.integral_nonneg (ha.trans hab.le)
    fun x _ => (ramp_unit _ _ _).1)

theorem ramp_upper (ha : 0 ≤ a) (hab : a < b) (ht : 0 ≤ θ) :
    target θ (ramp a b) ≤ max (θ-a) 0 := by
  let c := min a θ
  have hc : 0 ≤ c := le_min ha ht
  have hd : c ≤ θ := min_le_right .. 
  have h := (ramp_cont a b).intervalIntegrable (μ := volume)
  have he : Set.EqOn (ramp a b) (fun _ => 0) (Set.uIcc 0 c) := by
    rw [Set.uIcc_of_le hc]; exact fun x hx => below hab (hx.2.trans (min_le_left ..))
  rw [target,below hab ha,mul_zero,zero_add,
    ← intervalIntegral.integral_add_adjacent_intervals (h 0 c) (h c θ),
    intervalIntegral.integral_congr he,intervalIntegral.integral_zero,zero_add]
  refine (intervalIntegral.integral_mono_on hd (h c θ) (intervalIntegrable_const (c := (1:ℝ)))
    (fun x _ => (ramp_unit _ _ _).2)).trans_eq ?_
  rw [intervalIntegral.integral_const,smul_eq_mul,mul_one]
  dsimp only [c]
  rcases le_total a θ with hp|hp
  · rw [min_eq_left hp,max_eq_left (sub_nonneg.mpr hp)]
  rw [min_eq_right hp,max_eq_right (sub_nonpos.mpr hp),sub_self]

end Length

end Sweep
