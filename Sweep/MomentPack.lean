module

public import Sweep.MomentPair

/-! # Reassembling the dyadic bounds with a common prefactor -/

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


theorem diag_tier (hn : (Fintype.card α:ℝ) ≤ Q*(L:ℝ)^3)
    (hL : 1 ≤ (L:ℝ)) (f : ℝ) (hx : 0 ≤ X)
    (ht : thinError α k ≤ 1) (hc : Tier W (resource L f X ^ 2) C 24) :
    Tier W (resource L f X ^ 2) (diagPrice α n k (markLoss n k*C)) 29 := by
  have hz := one_le_pow₀ (resource_ge hL f hx) (n := 2)
  have h₁ := Tier.base (thinError_pos k) (ht.trans hz) W
  have h₂ := Tier.scale h.thinning ((h.slots hn f hx).shift h.cap).square
  have h₃ := Tier.scale (Bound.one (Nat.cast_nonneg _) h.levels)
    ((Tier.scale h.thinning hc).add h₁ h.small (sq_nonneg _))
  exact Tier.scale (Bound.one (by norm_num) (by linarith only [h.big]))
    ((h₂.add h₁ h.small (sq_nonneg _)).add h₃ h.small (sq_nonneg _))

theorem priced (hn : (Fintype.card α:ℝ) ≤ Q*(L:ℝ)^3)
    (hL : 1 ≤ (L:ℝ)) (f : ℝ) (hx : 0 ≤ X) (hΛ : 0 ≤ Λ)
    (hsmall : SmallTerms α η Λ k) :
    Tier W (resource L f X ^ 2) (fourthBound α L Q J m t n k R δ f X η κ Λ) 31 := by
  have h₁ := h.base hL f hx hΛ hsmall
  have h₂ := h.cross_tier hn hL f hx hΛ hsmall h₁
  have h₃ := h.diag_tier hn hL f hx hsmall.thin h₂
  have h₄ := Bound.one (by norm_num : (0:ℝ) ≤ 8) (show 8 ≤ W by linarith only [h.big])
  have h₅ := Bound.one (by norm_num : (0:ℝ) ≤ 47) (show 47 ≤ W by linarith only [h.big])
  exact ((Tier.scale h₄ h₁).add h₂ h.small (sq_nonneg _)).add (Tier.scale h₅ h₃)
    h.small (sq_nonneg _)

theorem factor {T : ℕ} (hn : (T:ℝ) ≤ Q*(L:ℝ)^3) (he : 0 < η) :
    Bound W (gatherFactor T n η) 10 := by
  have h₀ := Bound.zero zero_le_one le_rfl W
  have h₁ := Bound.one (by norm_num : (0:ℝ) ≤ 8) (show 8 ≤ W by linarith only [h.big])
  have h₂ := Bound.one (by norm_num : (0:ℝ) ≤ 16) (show 16 ≤ W by linarith only [h.big])
  have h₃ := Bound.one (by norm_num : (0:ℝ) ≤ 2048) (show 2048 ≤ W by linarith only [h.big])
  have h₄ := Bound.one (Nat.cast_nonneg _) h.boxes
  have h₅ : Bound W (T * (16*η)) 3 := by
    refine ⟨by positivity,le_trans (mul_le_mul_of_nonneg_right hn (by positivity)) ?_⟩
    exact le_trans (le_of_eq (by ring)) ((h₄.mul h₂).mul h.probes).2
  exact (h₁.mul ((h₅.add h₀ h.small).raise 2)).add
    (h₃.mul (((Bound.one (Nat.cast_nonneg _) h.levels).add h₀ h.small).raise 2)) h.small

theorem combined (hn : (Fintype.card α:ℝ) ≤ Q*(L:ℝ)^3)
    (hL : 1 ≤ (L:ℝ)) (f : ℝ) (hx : 0 ≤ X) (hΛ : 0 ≤ Λ) (he : 0 < η)
    (hsmall : SmallTerms α η Λ k) :
    gatherBill α L Q J m t n k R δ f X η κ Λ ≤ W^43 * (resource L f X ^ 2) := by
  have h₁ := h.priced hn hL f hx hΛ hsmall
  have h₂ : Bound W (δ^2)⁻¹ 2 := by rw [← inv_pow]; exact h.inverse.raise 2
  exact (Tier.scale (h.factor hn he) (h₁.divide h₂)).2

end Allowance

end Mott.Wind.Resolvent
