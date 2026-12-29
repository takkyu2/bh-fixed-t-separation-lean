module

public import Sweep.SlotLimit
public import Sweep.FourthChoice

/-! # Uniform short-cycle control before optimizing the mark count -/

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


def shortFactor (W v : ℝ) := 2*W^60*(1+3*v+48018*(3*v))+1

theorem short_factor {v W X Y : ℝ} (hL : 1 ≤ L) (hp : 1 ≤ H)
    (hs : 16*H^2+3 ≤ L) (hy : Y ≤ 1)
    (hh : (L:ℝ)^2 * X ≤ 2 * lowCost L H W (3*v*(L:ℝ)^3)
      (48018*(3*v*(L:ℝ)^3)) + Y) :
    X / L * H ≤ shortFactor W v := by
  have hl : 0 < (L:ℝ) := by positivity
  have ht : (0:ℝ) < H := by positivity
  have hv : (H:ℝ) ≤ (L:ℝ)^3 := by
    have := Nat.le_self_pow (by decide : 2 ≠ 0) H
    exact_mod_cast (le_trans (by omega : H ≤ L) (Nat.le_self_pow (by decide) L))
  apply le_of_mul_le_mul_left _ (pow_pos hl 3)
  rw [show (L:ℝ)^3*(X/L*H) = (L:ℝ)^2*X*H by field_simp]
  refine (mul_le_mul_of_nonneg_right hh ht.le).trans ?_
  rw [add_mul]
  have he : Y*H ≤ (L:ℝ)^3 := (mul_le_of_le_one_left ht.le hy).trans hv
  apply le_trans (add_le_add le_rfl he)
  unfold lowCost shortFactor
  exact le_of_eq (by field_simp)

namespace Parameters
variable (p : Parameters) {v : ℝ} {a : ℕ}

def shortBudget (v : ℝ) (e z : ℕ) :=
  (p.repair e z:ℝ) + (p.samples e z:ℝ) + shortFactor (p.prepared e z).W v

theorem short_poly (v : ℝ) (e : ℕ) :
    Moderate (fun z => p.shortBudget v e z) := by
  have hw := package_poly (p.traffic_poly e) (p.repair_poly e) (p.samples_poly e)
  exact ((p.repair_poly e).add (p.samples_poly e)).add
    ((((Moderate.const _).mul (hw.power 60)).mul (Moderate.const _)).add (Moderate.const 1))

theorem short_size (hv : 0 ≤ v)
    (hs : |p.shortBudget v e z| ≤ (z:ℝ)^a) (hz : z ≤ Nat.log 2 L) :
    p.repair e z ≤ (Nat.log 2 L)^a ∧ p.samples e z ≤ (Nat.log 2 L)^a ∧
      shortFactor (p.prepared e z).W v ≤ (Nat.log 2 L:ℝ)^a := by
  have ht := (le_abs_self _).trans (hs.trans
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hz) _))
  unfold shortBudget at ht
  have hh : 0 ≤ shortFactor (p.prepared e z).W v := by unfold shortFactor; positivity
  have h₁ := Nat.cast_nonneg (α:=ℝ) (p.repair e z)
  have h₂ := Nat.cast_nonneg (α:=ℝ) (p.samples e z)
  refine ⟨?_,?_,by linarith only [ht,h₁,h₂]⟩
  · exact_mod_cast (show (p.repair e z:ℝ) ≤ (Nat.log 2 L:ℝ)^a by linarith only [ht,h₂,hh])
  exact_mod_cast (show (p.samples e z:ℝ) ≤ (Nat.log 2 L:ℝ)^a by linarith only [ht,h₁,hh])

theorem short_gap (hh : 1 ≤ H) (hs : 16*H^2+3 ≤ L) (hm : p.repair e z ≤ H)
    (hp : p.samples e z ≤ H) :
    GapSize (p.prepared e z) L (p.repair e z) (p.cutoffArc e z L) H
      (p.intensity e z L) (Window.coarse L H) := by
  have hl : 0 < L := by omega
  have hv := Nat.le_self_pow (by decide : 2 ≠ 0) H
  refine ⟨div_le_div_of_nonneg_right (Nat.cast_le.mpr hp) (by positivity),?_,le_rfl,hs,hh,
    hm.trans hv,?_,Nat.div_le_self _ _⟩
  · rw [Window.coarse,div_le_div_iff₀ (by positivity) (by norm_num),one_mul]
    exact_mod_cast (le_trans (by omega : H*2 ≤ L) (Nat.le_self_pow (by decide) L))
  rw [Window.coarse,div_mul_cancel₀ _ (by positivity)]

end Parameters

end Mott.Wind.Scale
