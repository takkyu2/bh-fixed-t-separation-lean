module

public import Sweep.FoldShrink

/-! # Choosing the number of marks independently of the physical parameters -/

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

open Wind.Twin


theorem thin_log {b : ℕ} (hb : 2 ≤ b) (hl : 4096 ≤ Nat.log 2 L) (hh : (Nat.log 2 L)^b ≤ H) :
    4096 ≤ (H:ℝ) ∧ (L:ℝ)^216 * Real.exp (-(H:ℝ)) ≤ 1 := by
  have hr : (4096:ℝ) ≤ Nat.log 2 L := by exact_mod_cast hl
  have hm : (Nat.log 2 L:ℝ)^2 ≤ H := by
    exact_mod_cast (Nat.pow_le_pow_right (by omega : 0 < Nat.log 2 L) hb).trans hh
  have he : (2:ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp 1]
  have hs : (L:ℝ) ≤ Real.exp ((Nat.log 2 L:ℝ)+1) := by
    refine (show (L:ℝ) ≤ (2:ℝ)^(Nat.log 2 L + 1) by
      exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) L).le).trans ?_
    refine (pow_le_pow_left₀ (by norm_num) he _).trans_eq ?_
    rw [← Real.exp_nat_mul,Nat.cast_add,Nat.cast_one,mul_one]
  have h₀ := mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg (α:=ℝ) (Nat.log 2 L))
  refine ⟨by linarith only [hr,hm,h₀],(mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Nat.cast_nonneg _) hs 216) (Real.exp_pos _).le).trans ?_⟩
  rw [← Real.exp_nat_mul,← Real.exp_add,Real.exp_le_one_iff]
  norm_num
  linarith only [hm,hr,h₀]

namespace Parameters
variable (p : Parameters)
variable {a : ℕ} {v C : ℝ}

def errorScale (v C : ℝ) (e z : ℕ) :=
  (p.traffic e z:ℝ) + (p.repair e z:ℝ) + (p.samples e z:ℝ) +
    shrink (p.traffic e z) (p.repair e z) (p.prepared e z) v C


theorem thin_poly {f : ℕ → ℕ} (hq : Moderate (fun z => (f z:ℝ))) :
    Moderate (fun z => thinTrace (f z) (depth z) (depth z)) := by
  have := depth_poly
  have ht := space_poly hq
  unfold thinTrace coilPrice traceCost travelFactor spanFactor
  simp only [Nat.cast_one,div_one,Nat.cast_add,Nat.cast_mul]
  repeat' first | assumption | apply Moderate.const | apply Moderate.power |
    apply Moderate.add | apply Moderate.mul

theorem shell_charge_poly {f g : ℕ → ℕ} (hq : Moderate (fun z => (f z:ℝ)))
    (hm : Moderate (fun z => (g z:ℝ))) :
    Moderate (fun z => shellCharge (f z) (g z) (waveCut (f z) z)) := by
  have := wave_poly hq
  unfold shellCharge
  repeat' first | assumption | apply Moderate.const | apply Moderate.power |
    apply Moderate.add | apply Moderate.mul

set_option maxHeartbeats 650000 in
theorem error_poly (v C : ℝ) (e : ℕ) :
    Moderate (fun z => p.errorScale v C e z) := by
  have hq := p.traffic_poly e
  have hm := p.repair_poly e
  have hs := p.samples_poly e
  have hw := package_poly hq hm hs
  have h₁ := shell_charge_poly hq hm
  have h₂ := thin_poly hq
  have h₃ : Moderate (fun z => projectedCost (p.prepared e z).W v C) :=
    (Moderate.power 60 hw).mul (Moderate.const _)
  exact ((hq.add hm).add hs).add
    (((((Moderate.const _).mul (Moderate.power 60 hw)).mul (Moderate.const _)).add
        (Moderate.const _)).add (((Moderate.const _).mul h₂).mul
          (((Moderate.const _).mul (Moderate.power 2 h₁)).add ((Moderate.const _).mul h₃))) |>.add
            ((Moderate.const _).add h₃))

theorem error_window (hv : 0 ≤ v) (hl : 4096 ≤ Nat.log 2 L)
    (hb : |p.errorScale v C e z| ≤ (z:ℝ)^a) (hz : z ≤ Nat.log 2 L)
    (h : (Nat.log 2 L)^(a+2) ≤ H) (hh : H^2400 ≤ L) :
    Window.Range L H (p.traffic e z) (p.repair e z) ∧
    p.intensity e z L ≤ Window.coarse L H ∧
    shrink (p.traffic e z) (p.repair e z) (p.prepared e z) v C ≤ (Nat.log 2 L:ℝ)^a := by
  have h₀ := (le_abs_self _).trans (hb.trans
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hz) _))
  unfold errorScale at h₀
  have h₁ := Nat.cast_nonneg (α:=ℝ) (p.traffic e z)
  have h₂ := Nat.cast_nonneg (α:=ℝ) (p.repair e z)
  have h₃ := Nat.cast_nonneg (α:=ℝ) (p.samples e z)
  have h₄ := shrink_nonneg (p.traffic e z) (p.repair e z) (p.prepared e z) hv C
  have h₅ : (Nat.log 2 L:ℝ)^a ≤ H := by
    exact_mod_cast (Nat.pow_le_pow_right (by omega : 0 < Nat.log 2 L)
      (Nat.le_add_right a 2)).trans h
  obtain ⟨hl',ht⟩ := thin_log (by omega) hl h
  refine ⟨⟨hl',by exact_mod_cast hh,ht,?_,p.traffic_pos e z,?_⟩,?_,?_⟩
  · linarith only [h₀,h₂,h₃,h₄,h₅]
  · linarith only [h₀,h₁,h₃,h₄,h₅]
  · exact div_le_div_of_nonneg_right (by linarith only [h₀,h₁,h₂,h₄,h₅]) (by positivity)
  linarith only [h₀,h₁,h₂,h₃]

end Parameters

end Mott.Wind.Scale
