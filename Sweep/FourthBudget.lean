module

public import Sweep.FourthRates

/-! # A common polynomial majorant for all auxiliary factors -/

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

def packaging (Q m z b : ℕ) :=
  6144000 + (Q:ℝ) + m + waveCut Q z + suppress Q z + slowdown z +
  depth z + markLoss (depth z) (threshold z) + b +
  spending Q (depth z) m (timeCut Q (depth z)) 1 (waveCut Q z) +
  upright Q m 1 (waveCut Q z)

def prepare (Q m z b : ℕ) : Cutoffs where
  J := depth z
  N := depth z
  t := timeCut Q (depth z)
  n := depth z
  k := threshold z
  R := waveCut Q z
  δ := (suppress Q z)⁻¹
  ρ := (slowdown z:ℝ)⁻¹/2
  κ := (slowdown z:ℝ)⁻¹
  W := packaging Q m z b

set_option maxHeartbeats 650000 in
theorem pack_bounds (hq : 1 ≤ Q) {b : ℕ} (hη : η * (L:ℝ)^3 = b) :
    Resolvent.Allowance (packaging Q m z b) Q (depth z) m (timeCut Q (depth z)) (depth z) (threshold z)
      (waveCut Q z) (suppress Q z)⁻¹ η (slowdown z:ℝ)⁻¹ L := by
  have h₁ := spending_pos Q (depth z) m (timeCut Q (depth z)) 1 (waveCut Q z)
  have h₂ := upright_pos Q m 1 (waveCut Q z)
  have h₃ := waveCut_pos hq z
  have h₄ := suppress_pos Q z
  have h₅ : 0 ≤ markLoss (depth z) (threshold z) := by unfold markLoss; positivity
  have hd := slowdown_pos z
  have hn := Nat.cast_nonneg (α := ℝ) Q
  have hm := Nat.cast_nonneg (α := ℝ) m
  have hz := Nat.cast_nonneg (α := ℝ) (depth z)
  have hb := Nat.cast_nonneg (α := ℝ) b
  unfold packaging
  refine ⟨?_,?_,?_,Bound.one h₃.le ?_,Bound.zero (inv_pos.mpr h₄).le
    (inv_le_one_of_one_le₀ (suppression Q z)) _,?_,Bound.zero (inv_pos.mpr hd).le
    (inv_le_one_of_one_le₀ (slowdown_ge z)) _,?_,?_,Bound.one h₅ ?_,?_,Bound.one h₁ ?_,Bound.one h₂ ?_⟩
  all_goals try rw [inv_inv]; apply Bound.one (by positivity)
  all_goals try rw [hη]; apply Bound.one hb
  all_goals linarith only [h₁,h₂,h₃,h₄,h₅,hd,hn,hm,hz,hb]

theorem delay_poly : Moderate (fun z => (slowdown z:ℝ)) := by
  have := depth_poly
  unfold slowdown threshold
  push_cast
  repeat' first | assumption | apply Moderate.const | apply Moderate.power |
    apply Moderate.add | apply Moderate.mul

variable {q : ℕ → ℕ} (hq : Moderate (fun z => (q z:ℝ)))
include hq

theorem wave_poly : Moderate (fun z => waveCut (q z) z) := by
  exact ((Moderate.const _).mul (Moderate.power _ hq)).mul delay_poly

theorem charge_poly : Moderate (fun z => quartPrice (q z) (depth z) (depth z)) := by
  have := depth_poly
  have hs := space_poly hq
  unfold quartPrice coilBill traceCost coilPrice spanFactor travelFactor
  simp only [Nat.cast_one,div_one,Nat.cast_add,Nat.cast_mul]
  repeat' first | assumption | apply Moderate.const | apply Moderate.power |
    apply Moderate.add | apply Moderate.mul

theorem suppress_poly : Moderate (fun z => suppress (q z) z) := by
  have hc := charge_poly hq
  have hd := delay_poly
  unfold suppress
  repeat' first | assumption | apply Moderate.const | apply Moderate.power |
    apply Moderate.add | apply Moderate.mul

set_option maxHeartbeats 550000 in
theorem package_poly {l b : ℕ → ℕ} (hl : Moderate (fun z => (l z:ℝ)))
    (hb : Moderate (fun z => (b z:ℝ))) :
    Moderate (fun z => packaging (q z) (l z) z (b z)) := by
  have := depth_poly
  have hc := wave_poly hq
  have hd := delay_poly
  have hs := suppress_poly hq
  have hf := background_poly hq
  unfold packaging spending upright markLoss threshold
  push_cast
  repeat' first | assumption | apply Moderate.const | apply Moderate.power |
    apply Moderate.add | apply Moderate.mul

end Mott.Wind.Scale
