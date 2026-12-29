module

public import Sweep.MomentTier

/-! # Control of the three losses involving high powers of the number of active sites -/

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


structure SmallTerms (α : Type) [Fintype α] (η Λ : ℝ) (k : ℕ) : Prop where
  base : (350000 * worst η (univ : Finset α))^2 * Λ ≤ 1
  cross : gross α ^ 2 * Λ ≤ 1
  thin : thinError α k ≤ 1

theorem small_terms (ha : 350000 ≤ A) (hn : (Fintype.card α:ℝ) ≤ A)
    (he : 0 < η) (hr : 1/η ≤ A) (hΛ : 0 ≤ Λ) (ht : Bound A (A^18*Λ) 0)
    (hk : Bound A (A^24 * Real.exp (-(k:ℝ)/4)) 0) :
    SmallTerms α η Λ k := by
  have h : 2 ≤ A := by linarith
  have h₁ := Bound.zero zero_le_one le_rfl A
  have h₂ := Bound.one zero_le_two h
  have h₃ := Bound.one (Nat.cast_nonneg _) hn
  have h₄ := (Bound.one (by positivity) hr).add h₁ h
  have h₅ := Bound.one (by norm_num : (0:ℝ) ≤ 48019) (show 48019 ≤ A by linarith)
  have hw : Bound A (worst η (univ : Finset α)) 8 := by
    rw [worst,card_univ]
    exact (h₃.mul ((h₂.mul h₄).add h₁ h)).add (h₂.mul ((h₃.mul h₄).raise 2)) h
  have hg : Bound A (gross α) 4 := h₃.mul (h₅.mul (h₃.raise 2))
  refine ⟨absorb (one_le_two.trans h) (((Bound.one (by norm_num) ha).mul hw).raise 2)
    ht (by decide) hΛ,absorb (one_le_two.trans h) (hg.raise 2) ht (by decide) hΛ,?_⟩
  rw [thinError,← mul_assoc _ _ (Real.exp _)]
  exact absorb (one_le_two.trans h)
    (((h₂.mul (h₅.raise 2)).mul (h₃.raise 5)).mul (h₃.raise 2)) hk (by decide)
    (Real.exp_pos _).le

theorem small_product (ha : 2 ≤ A) {V P B T G S : ℝ}
    (hv : Bound A V 1) (hp : Bound A P 1) (hb : Bound A B 1) (ht : Bound A T 1)
    (hg : Bound A (A^24*G) 0) (hs : Bound A (A^24*S) 0)
    (hΛ : 0 ≤ Λ) (hh : Λ ≤ V*(B*(B*(1*G)))+P*(B*(B*(1*G)))+(T+T^2)*S) :
    Bound A (A^18*Λ) 0 := by
  have h := one_le_two.trans ha
  apply Bound.zero (by positivity)
  have h₁ := Bound.zero zero_le_one le_rfl A
  have hk := hb.mul (hb.mul (h₁.mul hg))
  have hf := ((hv.mul hk).add (hp.mul hk) ha).add ((ht.add (ht.raise 2) ha).mul hs) ha
  refine le_trans (mul_le_mul_of_nonneg_left hh (by positivity)) ?_
  apply le_of_mul_le_mul_left _ (show 0 < A^6 by positivity)
  rw [mul_one]
  refine le_trans (le_of_eq ?_) (hf.weaken h (by decide : _ ≤ 6)).2
  ring

end Mott.Wind.Resolvent
