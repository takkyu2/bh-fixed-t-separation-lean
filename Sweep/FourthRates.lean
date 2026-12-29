module

public import Sweep.FourthRadii

/-! # Joint choice of deletion weight and spatial cutoff -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Wind.Scale
set_option synthInstance.maxSize 512



open Atlas Atlas.Stack Mott.Patch Wind.Resolvent Sweep.Chain
open Schedule (Moderate)
variable {e z u g H L m N M κ : ℕ} {ℓ : Layout H}
set_option exponentiation.threshold 4096


open TestSet
variable {Q J k n t d F : ℕ} {R η κ' : ℝ}

def slowdown (z : ℕ) :=
  380 * depth z * (2 + (1+depth z)*(threshold z)^2) + 1
def waveCut (Q z : ℕ) := 1000000000000 * (Q:ℝ)^3 * slowdown z
def suppress (Q z : ℕ) :=
  4096 * quartPrice Q (depth z) (depth z) + 4*(162*(Q:ℝ)^3) * slowdown z + 1

theorem slowdown_ge (z : ℕ) : (1:ℝ) ≤ slowdown z :=
  Nat.one_le_cast.mpr (Nat.succ_pos _)

theorem slowdown_pos (z : ℕ) : (0:ℝ) < slowdown z := zero_lt_one.trans_le (slowdown_ge z)

theorem waveCut_pos (hq : 1 ≤ Q) (z : ℕ) : 0 < waveCut Q z := by
  have := slowdown_pos z
  unfold waveCut
  positivity

theorem suppression (Q z : ℕ) : 1 ≤ suppress Q z := by
  have := quartPrice_nn Q (depth z) (depth z)
  exact le_add_of_nonneg_left (by positivity)

theorem suppress_pos (Q z : ℕ) : 0 < suppress Q z := zero_lt_one.trans_le (suppression Q z)

theorem delay (z : ℕ) :
    380 * (slowdown z:ℝ)⁻¹ * depth z * markLoss (depth z) (threshold z) ≤ 1 := by
  apply le_of_mul_le_mul_left _ (slowdown_pos z)
  have := (slowdown_pos z).ne'
  rw [← mul_assoc,← mul_assoc,mul_left_comm, mul_inv_cancel₀ this,mul_one,mul_one]
  unfold slowdown markLoss
  push_cast
  exact le_add_of_nonneg_right zero_le_one

theorem bulk_wave (hq : 1 ≤ Q) (z : ℕ) : bulkRate Q (waveCut Q z) ≤ 1/4096 := by
  rw [bulkRate,div_le_iff₀ (waveCut_pos hq z),waveCut]
  linarith only [mul_le_mul_of_nonneg_left (slowdown_ge z) (by positivity : 0 ≤ (Q:ℝ)^3),
    show (0:ℝ) ≤ (Q:ℝ)^3 by positivity]

theorem signal_wave (Q z : ℕ) :
    (suppress Q z)⁻¹ * quartPrice Q (depth z) (depth z) ≤ 1/4096 := by
  rw [inv_mul_le_iff₀ (suppress_pos Q z),suppress]
  linarith only [show 0 ≤ (Q:ℝ)^3 * slowdown z by positivity]

theorem drain_wave (hq : 1 ≤ Q) (z : ℕ) :
    (slowdown z:ℝ)⁻¹/2 + drainCost Q (waveCut Q z) (suppress Q z)⁻¹ ≤ (slowdown z:ℝ)⁻¹ := by
  have hh := slowdown_pos z
  have h₁ : drainRate Q (waveCut Q z) ≤ (slowdown z:ℝ)⁻¹/4 := by
    rw [drainRate,div_le_iff₀ (waveCut_pos hq z),waveCut]
    field_simp
    nlinarith [show 0 ≤ (Q:ℝ)^3 by positivity]
  have h₂ : (suppress Q z)⁻¹ * (162*(Q:ℝ)^3) ≤ (slowdown z:ℝ)⁻¹/4 := by
    rw [inv_mul_le_iff₀ (suppress_pos Q z),← mul_div_assoc,le_div_iff₀ (by norm_num : (0:ℝ) < 4),← div_eq_mul_inv,le_div_iff₀ hh]
    unfold suppress
    linarith only [quartPrice_nn Q (depth z) (depth z)]
  unfold drainCost
  linarith

theorem bulk_time (hq : 1 ≤ Q) (z : ℕ) :
    bulkRate Q (waveCut Q z) + 4 * coefficient Q (depth z) / timeCut Q (depth z) ≤ 1/8 := by
  have ht : 64 * coefficient Q (depth z) ≤ timeCut Q (depth z) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_succ _))
  have hp : (0:ℝ) < timeCut Q (depth z) := Nat.cast_pos.mpr (Nat.succ_pos _)
  have hs : 4 * coefficient Q (depth z) / timeCut Q (depth z) ≤ 1/16 :=
    (div_le_iff₀ hp).mpr (by linarith)
  linarith only [hs,bulk_wave hq z]

end Mott.Wind.Scale
