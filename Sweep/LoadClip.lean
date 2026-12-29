module

public import Sweep.LoadMesh

/-! # Canonical separation for arbitrary bounded local observations -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Tags
set_option synthInstance.maxSize 512

open Patch Catalogue
variable {R L k n m d K : ℕ} {r t h w β ε b : ℝ}
  {x y : Site L}


variable [NeZero K] [NeZero L]
  {f : Site L → Finset (Film (Site L) K n m) → ℝ}
  (hf : ∀ x, (catalog (cubicGraph L) K n m).Local (sheet m (ball x d)) (f x))
include hf

omit [NeZero L] in
theorem clips_product (x y : Site L) :
    (catalog (cubicGraph L) K n m).Local (sheet m (ball x d) ∪ sheet m (ball y d))
      (fun Z => f x Z * f y Z) := by
  have hx := hf x
  have hy := hf y
  constructor
  · intro Z
    exact ⟨mul_nonneg (hx.1 Z).1 (hy.1 Z).1,
      (mul_le_mul (hx.1 Z).2 (hy.1 Z).2 (hy.1 Z).1 zero_le_one).trans_eq (one_mul _)⟩
  intro A B h
  refine congrArg₂ (· * ·) (hx.2 A B ?_) (hy.2 A B ?_)
  · exact fun p ⟨v,hv,he⟩ => h p ⟨v,mem_union_left _ hv,he⟩
  exact fun p ⟨v,hv,he⟩ => h p ⟨v,mem_union_right _ hv,he⟩


def clippedMean (x : Site L) (R : ℕ) (r t h : ℝ)
    (f : Site L → Finset (Film (Site L) K n m) → ℝ) :=
  (catalog (cubicGraph L) K n m).localMean (closedW (cubicRates L r) h t)
    (sheet m (ball x R)) (f x)

variable (H : Dilute (cubicGraph L) K n m (cubicRates L r) t)
    (hl : width R ≤ L) (hd : d ≤ R)
    (hh : |h| ≤ 1/8)
    (hz : chargeMean (cubicGraph L) K n m (cubicRates L r) t h = 0)
    (he : Real.exp (-(R:ℝ)) ≤ ε) (hs : sized L m (elapsed n m t) ε)
include H hl hd hh hz he hs

omit hd hl in
theorem single_clip (x : Site L) (k : ℕ) (hl' : width d ≤ L) :
    |(catalog (cubicGraph L) K n m).marked (closedW (cubicRates L r) h t)
      excess (-((k:ℕ):ℤ)) (f x) - clippedMean x R r t h f| ≤
      ε * localCost m d (k) := by
  obtain ⟨v,u,hv,hv',hu,hu',hb⟩ := hs
  have ha : Close.anchored (radius x) d (sheet m (ball x d)) := by
    intro c hc
    exact Nat.cast_le.mpr (mem_ball.mp (mem_product.mp hc).2)
  have hw : 0 ≤ ε := (Real.exp_pos _).le.trans he
  have hg := H.local_fixed hh hh (radial x) (fun _ => Nat.cast_nonneg _)
    (D := sheet m (ball x R)) (fun a ha => mem_product.mpr
      ⟨mem_univ _,mem_ball.mpr (Nat.cast_le.mp ha)⟩)
    (by simpa using hw) he (Nat.cast_nonneg _) ha (hf x)
    hz hv hv' hu hu' hb (-((k:ℕ):ℤ))
  refine hg.trans ?_
  rw [localCost,← mul_assoc ε ((2:ℝ)^((m+1)*(width d)^3))]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (ball_count hl' x m)) hw)
    (mul_pos (qcost_pos _) (Real.exp_pos _)).le

set_option maxHeartbeats 900000 in
theorem twin_clip (k : ℕ) (hfar : 2*R+1 < separation x y) :
    |(catalog (cubicGraph L) K n m).marked (closedW (cubicRates L r) h t)
      excess (-((k+(k):ℕ):ℤ)) (fun Z => f x Z * f y Z) -
      clippedMean x R r t h f * clippedMean y R r t h f| ≤
      ε * doubleCost m d (k) := by
  obtain ⟨v,u,hv,hv',hu,hu',hb⟩ := hs
  have ha : Close.anchored (eitherRadius x y) d (sheet m (ball x d) ∪ sheet m (ball y d)) := by
    intro c hc
    rcases mem_union.mp hc with hx|hy
    · exact min_le_of_left_le (Nat.cast_le.mpr (mem_ball.mp (mem_product.mp hx).2))
    exact min_le_of_right_le (Nat.cast_le.mpr (mem_ball.mp (mem_product.mp hy).2))
  have hc (a : Cell (Site L) m) (ha : eitherRadius x y a ≤ R) :
      a ∈ sheet m (ball x R) ∪ sheet m (ball y R) := by
    rcases min_le_iff.mp ha with hx|hy
    · exact mem_union_left _ (mem_product.mpr ⟨mem_univ _,mem_ball.mpr (Nat.cast_le.mp hx)⟩)
    exact mem_union_right _ (mem_product.mpr ⟨mem_univ _,mem_ball.mpr (Nat.cast_le.mp hy)⟩)
  have hw : 0 ≤ ε := (Real.exp_pos _).le.trans he
  have hg := H.local_fixed hh hh (either_radial x y)
    (fun _ => le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hc
    (by simpa using hw) he (Nat.cast_nonneg _) ha (clips_product hf x y)
    hz hv hv' hu hu' hb (-((k+(k):ℕ):ℤ))
  rw [apart_mean (catalog (cubicGraph L) K n m) (separated hfar m) (hf x)
    (hf y) (narrow_sheet _ _ hd) (narrow_sheet _ _ hd)] at hg
  refine hg.trans ?_
  have hl' : width d ≤ L := le_trans (by unfold width; omega : width d ≤ width R) hl
  have hcard := (card_union_le (sheet m (ball x d)) (sheet m (ball y d))).trans
    (Nat.add_le_add (ball_count hl' x m) (ball_count hl' y m))
  rw [doubleCost,← mul_assoc ε ((2:ℝ)^(2*((m+1)*(width d)^3))),two_mul ((m+1)*(width d)^3)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hcard) hw)
    (mul_pos (qcost_pos _) (Real.exp_pos _)).le

end Mott.Tags
