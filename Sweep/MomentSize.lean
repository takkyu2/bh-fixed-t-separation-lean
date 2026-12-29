module

public import Sweep.MomentRare

/-! # Separating the spatial volume from logarithmic losses -/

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


structure Allowance (W : ℝ) (Q J m t n k : ℕ) (R δ η κ : ℝ) (L : ℕ) : Prop where
  big : 6144000 ≤ W
  boxes : (Q:ℝ) ≤ W
  size : (m:ℝ) ≤ W
  range : Bound W R 1
  deletion : Bound W δ 0
  inverse : Bound W δ⁻¹ 1
  renewal : Bound W κ 0
  reciprocal : Bound W κ⁻¹ 1
  levels : (n:ℝ) ≤ W
  thinning : Bound W (markLoss n k) 1
  probes : Bound W (η * (L:ℝ)^3) 1
  first : Bound W (spending Q J m t 1 R) 1
  last : Bound W (upright Q m 1 R) 1

def resource (L : ℕ) (f X : ℝ) := (L:ℝ)^3 + f^2 + X

theorem resource_ge (hL : 1 ≤ (L:ℝ)) (f : ℝ) (hx : 0 ≤ X) : 1 ≤ resource L f X :=
  (one_le_pow₀ hL).trans ((le_add_of_nonneg_right (sq_nonneg _)).trans
    (le_add_of_nonneg_right hx))

namespace Allowance
variable (h : Allowance W Q J m t n k R δ η κ L)
include h

theorem small : 2 ≤ W := by linarith only [h.big]

omit h in
theorem volume (f : ℝ) (hx : 0 ≤ X) :
    Tier W (resource L f X) ((L:ℝ)^3) 0 :=
  Tier.base (by positivity) ((le_add_of_nonneg_right (sq_nonneg _)).trans
    (le_add_of_nonneg_right hx)) _

theorem slots (hn : (Fintype.card α:ℝ) ≤ Q*(L:ℝ)^3) (f : ℝ) (hx : 0 ≤ X) :
    Tier W (resource L f X) (Fintype.card α) 1 := by
  have hu := Tier.scale (Bound.one (Nat.cast_nonneg _) h.boxes) (volume (L := L) (W := W) f hx)
  exact ⟨Nat.cast_nonneg _,hn.trans hu.2⟩

theorem ordinary (f : ℝ) (hx : 0 ≤ X) :
    Tier W (resource L f X) (quartFee Q J m t L R δ f X) 4 := by
  have hz : 0 ≤ resource L f X := by unfold resource; positivity
  have h₁ : Tier W (resource L f X) (f^2) 0 :=
    Tier.base (sq_nonneg _) ((le_add_of_nonneg_left (by positivity)).trans
      (le_add_of_nonneg_right hx)) _
  have h₂ : Tier W (resource L f X) X 0 :=
    Tier.base hx (le_add_of_nonneg_left (by positivity)) _
  have h₃ := Tier.scale (Bound.one (by norm_num : (0:ℝ) ≤ 4) (show 4 ≤ W by linarith only [h.big]))
    ((Tier.scale h.deletion h₁).add h₂ h.small hz)
  have h₄ := Tier.scale h.first (volume (L := L) (W := W) f hx)
  have h₅ := Tier.scale h.last (volume (L := L) (W := W) f hx)
  have hs : spending Q J m t 1 R * (L:ℝ)^3 = spending Q J m t L R := by
    simp only [spending,Nat.cast_one,one_pow,mul_one]
  have hu : upright Q m 1 R * (L:ℝ)^3 = upright Q m L R := by
    simp only [upright,Nat.cast_one,one_pow,mul_one]
  rw [hs] at h₄
  rw [hu] at h₅
  exact (h₃.add h₄ h.small hz).add h₅ h.small hz

theorem base (hL : 1 ≤ (L:ℝ)) (f : ℝ) (hx : 0 ≤ X) (hΛ : 0 ≤ Λ)
    (hsmall : SmallTerms α η Λ k) :
    Tier W (resource L f X ^ 2) (fourthBase α L Q J m t R δ f X η Λ) 9 := by
  have hz := one_le_pow₀ (resource_ge hL f hx) (n := 2)
  have h₁ := Tier.base (by positivity) (hsmall.base.trans hz) W
  exact (h.ordinary f hx).square.add h₁ h.small (sq_nonneg _)

end Allowance

end Mott.Wind.Resolvent
