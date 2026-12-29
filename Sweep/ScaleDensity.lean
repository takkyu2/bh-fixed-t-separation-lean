module

public import Sweep.ScaleLocal

/-! # Number of probes and size of the longest missed loop -/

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

namespace Parameters
variable (p : Parameters)

theorem density_pos (z : ℕ) (hl : 0 < L) : 0 < p.densityRate z L := by
  unfold densityRate probes; positivity

theorem density_mul (z : ℕ) (hl : 0 < L) :
    p.densityRate z L * (L:ℝ)^3 = p.probes z :=
  div_mul_cancel₀ _ (by positivity)

theorem density_le (hl : 0 < L) (hs : 2 * p.probes z ≤ L) : p.densityRate z L ≤ 1/2 := by
  rw [densityRate,div_le_div_iff₀ (by positivity) (by norm_num),one_mul,mul_comm]
  exact_mod_cast hs.trans (Nat.le_self_pow (by decide : 3 ≠ 0) L)

theorem draw_count (hl : 0 < L) (hs : p.divisor z ≤ L) :
    (threshold z:ℝ) ≤ p.densityRate z L * p.short z L := by
  have hd : 0 < p.divisor z := Nat.succ_pos _
  have hf : 1 ≤ p.short z L := Nat.div_pos (hs.trans (Nat.le_self_pow (by decide) _)) hd
  have h : L^3 ≤ 2*p.divisor z * p.short z L := by
    have he := Nat.div_add_mod (L^3) (p.divisor z)
    have hx := Nat.mod_lt (L^3) hd
    have hy := Nat.le_mul_of_pos_right (p.divisor z) hf
    rw [mul_assoc]
    unfold short at *
    omega
  have he : threshold z * L^3 ≤ p.probes z * p.short z L := by
    refine (Nat.mul_le_mul_left _ h).trans ?_
    rw [← mul_assoc,mul_comm (threshold z)]
    exact Nat.mul_le_mul_right _ (by unfold probes; omega)
  rw [densityRate,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  exact_mod_cast he

theorem probes_lower (z : ℕ) :
    width (p.reach z)^3 ≤ p.probes z := by unfold probes; omega

theorem density_ge (z : ℕ) (hl : 0 < L) :
    1 / p.densityRate z L ≤ (L:ℝ)^3 := by
  rw [div_le_iff₀ (p.density_pos _ hl),mul_comm,p.density_mul _ hl]
  exact_mod_cast (Nat.succ_pos _ : 1 ≤ p.probes z)

end Parameters

end Mott.Wind.Scale
