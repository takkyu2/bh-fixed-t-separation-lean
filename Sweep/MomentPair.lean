module

public import Sweep.MomentSize

/-! # Counting two distinct marked arcs under the common volume bound -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Wind.Resolvent
set_option synthInstance.maxSize 512


open Mott.Wind.Scale
variable {A W x y Z V U : ℝ} {a b : ℕ}

open Sweep.Chain TestSet Spray
variable {α : Type} [Fintype α] {Q L J m t n k : ℕ}
variable {R δ f X η κ Λ : ℝ}

variable {B C : ℝ}

namespace Allowance
variable (h : Allowance W Q J m t n k R δ η κ L)
include h


theorem two : Bound W 2 1 := Bound.one zero_le_two h.small

theorem three : Bound W 3 1 := Bound.one (by norm_num) (by linarith only [h.big])

theorem cap : Bound W 48019 1 := Bound.one (by norm_num) (by linarith only [h.big])

theorem debris_tier (hn : (Fintype.card α:ℝ) ≤ Q*(L:ℝ)^3)
    (hL : 1 ≤ (L:ℝ)) (f : ℝ) (hx : 0 ≤ X) :
    Tier W (resource L f X) (debris α Q m) 7 := by
  have hz := resource_ge hL f hx
  have hm := (Bound.one (Nat.cast_nonneg _) h.size).raise 2
  have hq := Bound.one (Nat.cast_nonneg _) h.boxes
  have h₁ := ((Bound.one (by norm_num) h.big).mul hq).mul hm
  exact (Tier.scale h.two (Tier.scale h₁ (h.slots hn f hx))).add
    (Tier.ofBound (h.two.mul (h.cap.mul hm)) hz) h.small (zero_le_one.trans hz)

theorem open_tier (hn : (Fintype.card α:ℝ) ≤ Q*(L:ℝ)^3)
    (hL : 1 ≤ (L:ℝ)) (f : ℝ) (hx : 0 ≤ X) :
    Tier W (resource L f X) (openPrice α L Q m R) 10 := by
  have hz := zero_le_one.trans (resource_ge hL f hx)
  have hq := Bound.one (Nat.cast_nonneg _) h.boxes
  have h₁ := (Tier.scale h.three (h.slots hn f hx)).add
    (Tier.scale h.two (h.debris_tier hn hL f hx)) h.small hz
  exact h₁.add (Tier.scale ((h.three.mul (h.range.raise 2)).mul (hq.raise 2))
    (volume f hx)) h.small hz

theorem straight_tier (hn : (Fintype.card α:ℝ) ≤ Q*(L:ℝ)^3)
    (hL : 1 ≤ (L:ℝ)) (f : ℝ) (hx : 0 ≤ X) :
    Tier W (resource L f X ^ 2) (straightCost α L Q m R κ) 21 := by
  have h₁ := (h.open_tier hn hL f hx).square
  have h₂ := (h.slots hn f hx).shift (h.cap.mul (Bound.one (Nat.cast_nonneg _) h.size))
  exact (Tier.scale h.renewal h₁).add (h₂.square.divide h.reciprocal) h.small (sq_nonneg _)

theorem cross_tier (hn : (Fintype.card α:ℝ) ≤ Q*(L:ℝ)^3)
    (hL : 1 ≤ (L:ℝ)) (f : ℝ) (hx : 0 ≤ X) (hΛ : 0 ≤ Λ)
    (hsmall : SmallTerms α η Λ k) (hb : Tier W (resource L f X ^ 2) B 9) :
    Tier W (resource L f X ^ 2) (fourthCross α L Q m R κ B Λ) 24 := by
  have hz := one_le_pow₀ (resource_ge hL f hx) (n := 2)
  have h₁ := h.straight_tier hn hL f hx
  have h₂ := (Bound.one (by norm_num : (0:ℝ) ≤ 32) (show 32 ≤ W by linarith only [h.big])).mul
    h.renewal
  have h₃ := Tier.base (by positivity) (hsmall.cross.trans hz) W
  exact Tier.scale h.two ((h₁.add (Tier.scale h₂ hb) h.small (sq_nonneg _)).add h₃
    h.small (sq_nonneg _))

end Allowance

end Mott.Wind.Resolvent
