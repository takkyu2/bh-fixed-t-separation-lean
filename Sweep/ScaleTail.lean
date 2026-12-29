module

public import Sweep.ScalePowers

/-! # Simultaneous exponential suppression of the three exceptional events -/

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

variable {ε A : ℝ}

theorem canopy_tail (ha : 0 ≤ A) (hd : A ≤ (2:ℝ)^depth z)
    (he : 0 ≤ ε) (hu : ε ≤ 1/1024) :
    Bound A (A^24 * (ε^3)^depth z) 0 := by
  apply Bound.zero (by positivity)
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha hd 24) (by positivity :
    0 ≤ (ε^3)^depth z)).trans ?_
  rw [← pow_mul,Nat.mul_comm,pow_mul,← mul_pow]
  refine pow_le_one₀ (by positivity) ?_
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ he hu 3)
    (by positivity : (0:ℝ) ≤ 2^24)).trans (by norm_num)

theorem peak_tail (ha : 0 ≤ A) (hd : A ≤ (2:ℝ)^depth z) :
    Bound A (A^24 * Real.exp (-(threshold z:ℝ)/20)) 0 := by
  apply Bound.zero (by positivity)
  have hh := hd.trans (pow_le_pow_left₀ (by norm_num)
    (by linarith [Real.add_one_le_exp 1] : (2:ℝ) ≤ Real.exp 1) _)
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha hh 24)
    (Real.exp_pos _).le).trans ?_
  rw [← pow_mul,← Real.exp_nat_mul,← Real.exp_add,Real.exp_le_one_iff]
  unfold threshold
  push_cast
  linarith [Nat.cast_nonneg (α := ℝ) (depth z)]

theorem spray_tail {η : ℝ} {F : ℕ} (ha : 0 ≤ A) (hd : A ≤ (2:ℝ)^depth z)
    (hf : (threshold z:ℝ) ≤ η * F) :
    Bound A (A^24 * Real.exp (-η * F)) 0 := by
  apply Bound.zero (by positivity)
  refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
    (peak_tail ha hd).2
  linarith only [hf,Nat.cast_nonneg (α := ℝ) (threshold z)]

theorem tile_budget (hc : Climb ℓ g u z L) :
    ((↑((ℓ.b^(ℓ.d-ℓ.n))^3:ℕ)):ℝ) ≤ (L:ℝ)^3 := by
  have hh := hc.short
  have hl : ℓ.b^(ℓ.d-ℓ.n) ≤ ℓ.sideAt ℓ.d :=
    (Nat.pow_le_pow_right ℓ.base_pos (Nat.sub_le _ _)).trans (Nat.le_mul_of_pos_left _ ℓ.width)
  exact_mod_cast Nat.pow_le_pow_left (by omega : ℓ.b^(ℓ.d-ℓ.n) ≤ L) 3

end Mott.Wind.Scale
