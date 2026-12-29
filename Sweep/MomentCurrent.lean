module

public import Sweep.MomentPack
public import Sweep.BaseCharge

/-! # An affine majorant in fourth moments of the oriented currents -/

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


def fourthCost (L : ℕ) (W G Y : ℝ) :=
  W^60 * (((L:ℝ)^3)^2 + G + Y)

theorem fourthCost_pos (L : ℕ) (W : ℝ) (hx : 0 ≤ X) (hy : 0 ≤ y) :
    0 ≤ fourthCost L W X y := by unfold fourthCost; positivity

theorem fourthCost_eval {Ω : Type} (P : Weighted Ω) (hp : P.total = 1)
    (L : ℕ) (W : ℝ) (G Y : Ω → ℝ) :
    P.eval (fun z => fourthCost L W (G z) (Y z)) =
      fourthCost L W (P.eval G) (P.eval Y) := by
  simp only [fourthCost,Weighted.eval_mul,Weighted.eval_add,P.const_eval hp]

theorem fourthCost_mono (L : ℕ) (W : ℝ) (hx : x ≤ X) (hy : y ≤ V) :
    fourthCost L W x y ≤ fourthCost L W X V := by unfold fourthCost; gcongr

namespace Allowance
variable (h : Allowance W Q J m t n k R δ η κ L)
include h

theorem oriented (f : ℝ) (hx : 0 ≤ X) (hy : 0 ≤ y) (hxy : X ≤ baseBudget L Q y) :
    Tier W (resource L f y) (resource L f X) 8 := by
  have hz : 0 ≤ resource L f y := by unfold resource; positivity
  have h₁ : Tier W (resource L f y) ((L:ℝ)^3 + f^2) 0 :=
    Tier.base (by positivity) (le_add_of_nonneg_right hy) _
  have h₂ : Tier W (resource L f y) y 0 :=
    Tier.base hy (le_add_of_nonneg_left (by positivity)) _
  have h₃ := Bound.one (Nat.cast_nonneg _) h.boxes
  have h₄ := Bound.one (by norm_num : (0:ℝ) ≤ 4) (show 4 ≤ W by linarith only [h.big])
  have h₅ := Bound.one (by norm_num : (0:ℝ) ≤ 512000) (show 512000 ≤ W by linarith only [h.big])
  have h₆ := (Bound.zero zero_le_one le_rfl W).add (h₅.mul h₃) h.small
  have h₇ := (Tier.scale (h.three.mul h₃) (volume (L := L) f hy)).add h₂ h.small hz
  have h₈ : Tier W (resource L f y) (baseBudget L Q y) 7 := (Tier.scale h₄ h₇).shift h₆
  exact h₁.add (show Tier W (resource L f y) X 7 from ⟨hx,hxy.trans h₈.2⟩) h.small hz

theorem affine (hn : (Fintype.card α:ℝ) ≤ Q*(L:ℝ)^3)
    (hL : 1 ≤ (L:ℝ)) (f : ℝ) (hx : 0 ≤ X) (hy : 0 ≤ y)
    (hxy : X ≤ baseBudget L Q y) (hΛ : 0 ≤ Λ) (he : 0 < η)
    (hsmall : SmallTerms α η Λ k) :
    gatherBill α L Q J m t n k R δ f X η κ Λ ≤ fourthCost L W ((f^2)^2) (y^2) := by
  let U := ((L:ℝ)^3)^2 + (f^2)^2 + y^2
  have hu : Tier W U (resource L f y ^ 2) 1 := by
    refine ⟨sq_nonneg _,?_⟩
    apply le_trans _ (mul_le_mul_of_nonneg_right h.three.2 (by unfold U; positivity))
    unfold resource U
    linarith only [sq_nonneg ((L:ℝ)^3 - f^2),sq_nonneg ((L:ℝ)^3-y),sq_nonneg (f^2-y)]
  have hv := (h.oriented f hx hy hxy).square
  refine (h.combined hn hL f hx hΛ he hsmall).trans ?_
  have hw : 0 ≤ W := by linarith only [h.small]
  refine (mul_le_mul_of_nonneg_left hv.2 (by positivity : 0 ≤ W^43)).trans ?_
  rw [← mul_assoc,← pow_add]
  exact (Tier.scale (show Bound W (W^(43+8*2)) (43+8*2) from ⟨by positivity,le_rfl⟩) hu).2

end Allowance

end Mott.Wind.Resolvent
