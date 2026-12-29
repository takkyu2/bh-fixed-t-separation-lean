module

public import Sweep.ReserveLaw
public import Sweep.TwinSum

/-! # Grand canonical covariance at separated sites for any two bounded local functions -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Spatial
set_option synthInstance.maxSize 512

open Patch Catalogue Tags
variable {R L k n m d K : ℕ} {r t h w β ε : ℝ} {x y : Site L}
variable [NeZero K] [NeZero L]
  {f g : Finset (Film (Site L) K n m) → ℝ}
  (H : Dilute (cubicGraph L) K n m (cubicRates L r) t)
  (hl : width d ≤ L) (hd : d ≤ R) (hh : |h| ≤ 1/8)

def pairSlack (m d R : ℕ) :=
  Real.exp (-(R:ℝ)) * (2:ℝ)^(2*((m+1)*(width d)^3)) * Real.exp d

theorem pairSlack_pos (m d R : ℕ) : 0 < pairSlack m d R := by
  unfold pairSlack
  positivity

def nearby (H : Dilute (cubicGraph L) K n m (cubicRates L r) t)
    (h : ℝ) (R : ℕ) (x : Site L) :=
  (catalog (cubicGraph L) K n m).grandLaw (H.nonneg h) (sheet m (ball x R))

def grand (H : Dilute (cubicGraph L) K n m (cubicRates L r) t) (h : ℝ) :=
  (catalog (cubicGraph L) K n m).grandLaw (H.nonneg h) univ

omit [NeZero L] in
theorem nearby_total (h : ℝ) (R : ℕ) (x : Site L) : (nearby H h R x).total = 1 :=
  grand_total _ _ _

omit [NeZero L] in
theorem grand_total' (h : ℝ) : (grand H h).total = 1 := grand_total _ _ _

include hl hd hh in
theorem grand_pair
    (hf : (catalog (cubicGraph L) K n m).Local (sheet m (ball x d)) f)
    (hg : (catalog (cubicGraph L) K n m).Local (sheet m (ball y d)) g)
    (hs : 2*R+1 < separation x y) :
    |(grand H h).eval (fun Z => f Z * g Z) -
      (nearby H h R x).eval f * (nearby H h R y).eval g| ≤ pairSlack m d R := by
  rw [grand,nearby,nearby,grand_eval,grand_eval,grand_eval]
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
  have hw := (Real.exp_pos (-(R:ℝ))).le
  have hu := H.local_grand hh hh (either_radial x y)
    (fun _ => le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hc
    (by simpa using hw) le_rfl (Nat.cast_nonneg _) ha (hf.mul hg)
  rw [apart_mean (catalog (cubicGraph L) K n m) (Tags.separated hs m) hf hg (narrow_sheet _ _ hd) (narrow_sheet _ _ hd)] at hu
  refine hu.trans ?_
  have hcard := (card_union_le (sheet m (ball x d)) (sheet m (ball y d))).trans
    (Nat.add_le_add (ball_count hl x m) (ball_count hl y m))
  rw [pairSlack,two_mul ((m+1)*(width d)^3)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hcard) hw) (Real.exp_pos _).le

end Mott.Spatial
