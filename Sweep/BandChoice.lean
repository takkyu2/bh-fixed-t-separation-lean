module

public import Sweep.BandGrowth

/-! # Admissible low-frequency parameters above a power of the logarithm -/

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



open Spatial Spatial.Bands
namespace Parameters
variable (p : Parameters)
variable {v C β : ℝ} {a b : ℕ}


set_option maxHeartbeats 750000 in
theorem select_band (hv : 0 ≤ v) (hl : 4096 ≤ Nat.log 2 L)
    (hb : |p.bandSize v β e z| ≤ (z:ℝ)^a) (hz : z ≤ Nat.log 2 L)
    (hn : window (p.traffic e z) L ≤ 2^(depth z))
    (hr : (Nat.log 2 L)^(a+2) ≤ H) (hh : H^2400 ≤ L)
    (ht : (Nat.log 2 L)^a ≤ t) (hi : t^1000 ≤ H) (hs : (t:ℝ)^100000 ≤ R) (hs' : R ≤ L) :
    (p.bands e z L H t R).Input L H ∧
    p.intensity e z L ≤ Window.coarse L H ∧
    p.m+1 ≤ t ∧ reserveCost p.m β ≤ t ∧ p.bandCap v e z ≤ (Nat.log 2 L:ℝ)^a := by
  have h₀ := (le_abs_self _).trans (hb.trans
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hz) _))
  have h₁ : (Nat.log 2 L:ℝ)^a ≤ t := by exact_mod_cast ht
  have h₂ : (Nat.log 2 L:ℝ)^a ≤ H := by
    exact_mod_cast (Nat.pow_le_pow_right (by omega : 0 < Nat.log 2 L)
      (Nat.le_add_right a 2)).trans hr
  have h₃ := Nat.cast_nonneg (α:=ℝ) (p.traffic e z)
  have h₄ := Nat.cast_nonneg (α:=ℝ) (p.repair e z)
  have h₅ := Nat.cast_nonneg (α:=ℝ) (p.samples e z)
  have h₆ := Nat.cast_nonneg (α:=ℝ) (depth z)
  have h₇ := Nat.cast_nonneg (α:=ℝ) (p.m+1)
  have h₈ := reserveCost_pos p.m β
  have h₉ := p.cap_nn hv e z
  unfold bandSize at h₀
  obtain ⟨hl',hthin⟩ := thin_log (by omega) hl hr
  have hq : (p.traffic e z:ℝ) ≤ (Nat.log 2 L:ℝ)^a := by linarith
  have hm : (p.repair e z:ℝ) ≤ (Nat.log 2 L:ℝ)^a := by linarith
  refine ⟨⟨?_,Nat.cast_le.mp (hq.trans h₁),Nat.cast_le.mp (hm.trans h₁),?_,rfl,hi,rfl,
    ⟨hl',by exact_mod_cast hh,hthin,hq.trans h₂,p.traffic_pos e z,hm.trans h₂⟩,hn,hs,hs'⟩,
    div_le_div_of_nonneg_right ?_ (by positivity),?_,?_,?_⟩
  · change 512128 ≤ t
    exact_mod_cast (show (512128:ℝ) ≤ t by linarith)
  · exact Nat.cast_le.mp (show (depth z:ℝ) ≤ t by linarith)
  · change (p.samples e z:ℝ) ≤ H; linarith
  · exact Nat.cast_le.mp (show ((p.m+1:ℕ):ℝ) ≤ t by linarith)
  · linarith
  linarith

end Parameters

end Mott.Wind.Scale
