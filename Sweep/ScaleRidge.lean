module

public import Sweep.ScaleAreas

/-! # Controlling the spatial mean and the dyadic winding coefficients -/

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

theorem depth_poly : Moderate (fun z => (depth z:ℝ)) := by
  unfold depth
  push_cast
  exact Moderate.power _ Moderate.linear

theorem ceilings {f : ℕ → ℝ} (hn : ∀ z, 0 ≤ f z) (hm : Moderate f) :
    Moderate (fun z => (⌈f z⌉₊:ℝ)) := by
  obtain ⟨a,ha⟩ := hm.add (Moderate.const 1)
  refine ⟨a,?_⟩
  filter_upwards [ha] with z hz
  rw [abs_of_nonneg (Nat.cast_nonneg _)]
  exact (Nat.ceil_lt_add_one (hn z)).le.trans ((le_abs_self _).trans hz)

def timeCut (Q J : ℕ) := ⌈64 * coefficient Q J⌉₊ + 1
def freqCut (Q : ℕ) := 16 * (160 * (Q:ℝ)^3 * 32008)

theorem freq_pos {Q : ℕ} (hq : 1 ≤ Q) : 0 < freqCut Q := by
  unfold freqCut; positivity

theorem residual_small {Q : ℕ} (hq : 1 ≤ Q) (J : ℕ) :
    bulkRate Q (freqCut Q) + 4 * coefficient Q J / timeCut Q J ≤ 1/8 := by
  have ht : 64 * coefficient Q J ≤ timeCut Q J :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_succ _))
  have hp : (0:ℝ) < timeCut Q J := Nat.cast_pos.mpr (Nat.succ_pos _)
  rw [show (1:ℝ)/8 = 1/16+1/16 by norm_num,bulkRate]
  refine add_le_add ((div_le_iff₀ (freq_pos hq)).mpr ?_) ((div_le_iff₀ hp).mpr ?_)
  · unfold freqCut; exact le_of_eq (by ring)
  linarith only [ht]

variable {Q : ℕ → ℕ} (hq : Moderate (fun z => (Q z:ℝ)))
include hq

theorem space_poly : Moderate (fun z => spaceCost (Q z) (depth z)) := by
  have := depth_poly
  unfold spaceCost lineCost
  repeat' first | assumption | apply Moderate.const | apply Moderate.power |
    apply Moderate.add | apply Moderate.mul

theorem small_poly : Moderate (fun z => traceSmall (Q z) (depth z) 1 1) := by
  have := depth_poly
  have hs := space_poly hq
  unfold traceSmall traceCost Sweep.Chain.balance Sweep.Chain.decay multiplier decayFactor heatFactor
  simp only [Nat.cast_one,div_one]
  repeat' first | assumption | apply Moderate.const | apply Moderate.power |
    apply Moderate.add | apply Moderate.mul

theorem coeff_poly : Moderate (fun z => coefficient (Q z) (depth z)) := by
  have := small_poly hq
  unfold coefficient travelFactor
  repeat' first | assumption | apply Moderate.const | apply Moderate.power |
    apply Moderate.mul

theorem time_poly : Moderate (fun z => (timeCut (Q z) (depth z):ℝ)) := by
  unfold timeCut
  simp only [Nat.cast_add,Nat.cast_one]
  exact (ceilings (fun z => mul_nonneg (by norm_num) (coefficient_pos (Q z) (depth z)))
    ((Moderate.const 64).mul (coeff_poly hq))).add (Moderate.const _)

theorem freq_poly : Moderate (fun z => freqCut (Q z)) := by
  unfold freqCut
  repeat' first | assumption | apply Moderate.const | apply Moderate.power |
    apply Moderate.mul

theorem price_poly : Moderate (fun z => Resolvent.price (Q z) (depth z) (depth z)) := by
  have := depth_poly
  have hs := space_poly hq
  unfold Resolvent.price coilBill traceCost coilPrice spanFactor travelFactor
  simp only [Nat.cast_one,div_one,Nat.cast_add,Nat.cast_mul]
  repeat' first | assumption | apply Moderate.const | apply Moderate.power |
    apply Moderate.add | apply Moderate.mul

theorem background_poly :
    Moderate (fun z => background (Q z) (depth z) (timeCut (Q z) (depth z))) := by
  have := depth_poly
  have ht := time_poly hq
  have hs := small_poly hq
  unfold background traceBase immediate multiplier travelFactor
  simp only [Nat.cast_one,Nat.cast_pow]
  repeat' first | assumption | apply Moderate.const | apply Moderate.power |
    apply Moderate.add | apply Moderate.mul

end Mott.Wind.Scale
