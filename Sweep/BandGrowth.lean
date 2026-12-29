module

public import Sweep.BandReduction
public import Sweep.FoldBudget

/-! # The normalized current costs grow at most polynomially in the auxiliary height -/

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


def bandCap (v : ℝ) (e z : ℕ) :=
  boundBase (p.traffic e z) (p.repair e z) (p.prepared e z) v + 1 + 48018

private def formula (q a s d w v l : ℝ) :=
  8*(48018*(3*v)) + (3*(160*q^3*32008)+8*(3*s*(1+3*(198144*q^3)))) *
    ((q+12288000*q^2*a^2)*l^3 + 2*(4/3*((4*(4*(3*q*l^3+48018*(3*v))*(1+512000*q)) +
      (67584000*q^2*a^2+3*q+4*d+3*w^2*q^2)*l^3)+1))) + 1 + 1 + 48018

private theorem formula_poly (v l : ℝ) {q a s d w : ℕ → ℝ} (hq : Moderate q) (ha : Moderate a)
    (hs : Moderate s) (hd : Moderate d) (hw : Moderate w) :
    Moderate (fun z => formula (q z) (a z) (s z) (d z) (w z) v l) := by
  unfold formula
  repeat' first | assumption | apply Moderate.const | apply Moderate.power |
    apply Moderate.add | apply Moderate.mul

theorem cap_poly (v : ℝ) (e : ℕ) : Moderate (fun z => p.bandCap v e z) :=
  formula_poly v ((1:ℕ):ℝ) (p.traffic_poly e) (p.repair_poly e) (small_poly (p.traffic_poly e))
    (background_poly (p.traffic_poly e)) (wave_poly (p.traffic_poly e))

def bandSize (v β : ℝ) (e z : ℕ) :=
  512128 + ((p.m+1:ℕ):ℝ) + reserveCost p.m β + (depth z:ℝ) + (p.traffic e z:ℝ) +
    (p.repair e z:ℝ) + (p.samples e z:ℝ) + p.bandCap v e z

theorem band_poly (v β : ℝ) (e : ℕ) : Moderate (fun z => p.bandSize v β e z) :=
  (((((((Moderate.const _).add (Moderate.const _)).add (Moderate.const _)).add depth_poly).add
    (p.traffic_poly e)).add (p.repair_poly e)).add (p.samples_poly e)).add (p.cap_poly v e)

theorem cap_nn (hv : 0 ≤ v) (e z : ℕ) : 0 ≤ p.bandCap v e z :=
  add_nonneg (add_nonneg (bound_pos hv _ _ _) zero_le_one) (by norm_num)

def bands (e z L H t : ℕ) (R : ℝ) : Bands where
  Q := p.traffic e z
  m := p.repair e z
  H := t^1000
  t := t
  N := depth z
  r := Window.coarse L H
  R := R

end Parameters

end Mott.Wind.Scale
