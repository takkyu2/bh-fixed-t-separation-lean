module

public import Sweep.FourthBudget

/-! # A small fraction of the volume and the new density of pins -/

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
namespace Parameters
variable (p : Parameters)


def denominator (e z : ℕ) := p.divisor z + 2 * slowdown z * p.traffic e z
def cutoffArc (e z L : ℕ) := L^3 / p.denominator e z
def samples (e z : ℕ) := 4096 * p.traffic e z + 2 * p.denominator e z * threshold z + 1
def intensity (e z L : ℕ) := (p.samples e z:ℝ)/(L:ℝ)^3
def prepared (e z : ℕ) := prepare (p.traffic e z) (p.repair e z) z (p.samples e z)

theorem denominator_poly (e : ℕ) : Moderate (fun z => (p.denominator e z:ℝ)) := by
  have hd := p.divisor_poly
  have he := delay_poly
  have ht := p.traffic_poly e
  unfold denominator
  push_cast
  repeat' first | assumption | apply Moderate.const | apply Moderate.mul | apply Moderate.add

theorem samples_poly (e : ℕ) : Moderate (fun z => (p.samples e z:ℝ)) := by
  have hd := depth_poly
  have he := p.denominator_poly e
  have ht := p.traffic_poly e
  unfold samples threshold
  push_cast
  exact (((Moderate.const _).mul ht).add
    (((Moderate.const _).mul he).mul ((Moderate.const _).mul hd))).add (Moderate.const _)

theorem intensity_pos (e z : ℕ) (hl : 0 < L) : 0 < p.intensity e z L := by
  unfold intensity samples; positivity

theorem intensity_mul (e z : ℕ) (hl : 0 < L) :
    p.intensity e z L * (L:ℝ)^3 = p.samples e z :=
  div_mul_cancel₀ _ (by positivity)

theorem intensity_le (hl : 0 < L) (hs : 32 * p.samples e z ≤ L) :
    16 * p.intensity e z L ≤ 1/2 := by
  rw [intensity,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by norm_num),one_mul,
    mul_right_comm,show (16:ℝ)*2 = 32 by norm_num]
  exact_mod_cast hs.trans (Nat.le_self_pow (by decide : 3 ≠ 0) L)

theorem intensity_ge (e z : ℕ) (hl : 0 < L) :
    1 / p.intensity e z L ≤ (L:ℝ)^3 := by
  rw [div_le_iff₀ (p.intensity_pos _ _ hl),mul_comm,p.intensity_mul _ _ hl]
  exact_mod_cast (Nat.succ_pos _ : 1 ≤ p.samples e z)

theorem arc_fraction (e z L : ℕ) :
    (p.cutoffArc e z L:ℝ) * p.traffic e z ≤ (slowdown z:ℝ)⁻¹/2 * (L:ℝ)^3 := by
  have h : 2*slowdown z*p.traffic e z * p.cutoffArc e z L ≤ L^3 :=
    (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)).trans (Nat.mul_div_le _ (p.denominator e z))
  have hd := slowdown_pos z
  rw [div_mul_eq_mul_div,le_div_iff₀ (by norm_num : (0:ℝ) < 2),le_inv_mul_iff₀ hd]
  rw [show (slowdown z:ℝ) * (p.cutoffArc e z L * p.traffic e z * 2) =
    2 * slowdown z * p.traffic e z * p.cutoffArc e z L by ring]
  exact_mod_cast h

theorem flagged (hl : 0 < L) (hs : p.denominator e z ≤ L) :
    (threshold z:ℝ) ≤ p.intensity e z L * p.cutoffArc e z L := by
  have hd : 0 < p.denominator e z := by unfold denominator divisor; positivity
  have hf : 1 ≤ p.cutoffArc e z L := Nat.div_pos (hs.trans (Nat.le_self_pow (by decide) _)) hd
  have h : L^3 ≤ 2*p.denominator e z * p.cutoffArc e z L := by
    have he := Nat.div_add_mod (L^3) (p.denominator e z)
    have hx := Nat.mod_lt (L^3) hd
    have hy := Nat.le_mul_of_pos_right (p.denominator e z) hf
    rw [mul_assoc]
    unfold cutoffArc at *
    omega
  have he : threshold z * L^3 ≤ p.samples e z * p.cutoffArc e z L := by
    refine (Nat.mul_le_mul_left _ h).trans ?_
    rw [← mul_assoc,mul_comm (threshold z)]
    exact Nat.mul_le_mul_right _ (by unfold samples; omega)
  rw [intensity,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  exact_mod_cast he

end Parameters

end Mott.Wind.Scale
