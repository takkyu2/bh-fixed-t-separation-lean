module

public import Sweep.SpaceMean

/-! # A path sampled once per distance level meets a ball only linearly often -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Sweep.Chain
set_option synthInstance.maxSize 512

open Current
open Mott (separation sep_triangle sep_symm sep_self)
variable {L R T : ℕ} [NeZero L] {a b c : Site L} {f : Site L → ℝ}
variable {Y : Type} [Fintype Y] {p : Y → Site L}

def Thin (a : Site L) (p : Y → Site L) := Function.Injective fun i => separation a (p i)

omit [NeZero L] [Fintype Y] in
theorem Thin.injective (h : Thin a p) : Function.Injective p :=
  fun _ _ hij => h (congrArg (separation a) hij)

omit [NeZero L] in
theorem Thin.sparse (h : Thin a p) (R : ℕ) (x : Site L) :
    #{i | x ∈ near (p i) R} ≤ 2*R+1 := by
  rw [← card_range (2*R+1)]
  refine card_le_card_of_injOn (fun i => separation a (p i) + R - separation a x) ?_ ?_
  · intro i hi
    have he := in_near.mp (mem_filter.mp hi).2
    have h₁ : separation x (p i) = separation (p i) x := sep_symm _ _
    have h₂ : separation a (p i) ≤ separation a x + separation x (p i) := sep_triangle _ _ _
    apply mem_range.mpr
    dsimp only
    omega
  intro i hi j hj hij
  apply h
  have h₁ := in_near.mp (mem_filter.mp hi).2
  have h₂ := in_near.mp (mem_filter.mp hj).2
  have h₃ : separation a x ≤ separation a (p i) + separation (p i) x := sep_triangle _ _ _
  have h₄ : separation a x ≤ separation a (p j) + separation (p j) x := sep_triangle _ _ _
  dsimp only at hij ⊢
  omega

set_option maxHeartbeats 800000 in
theorem Thin.terminal (h : Thin a p) (f : Site L → ℝ) :
    ∑ i, smoothAt (3*L) f (p i)^2 ≤ 7 * testSize f := by
  have hp := side_pos L
  have hb (i : Y) :
      (L:ℝ)^3 * smoothAt (3*L) f (p i)^2 ≤ ∑ x ∈ near (p i) (3*L), f x ^ 2 := by
    have hh := sample_sq (3*L) f (p i) 0
    simp only [sub_zero] at hh
    have hc : (L:ℝ)^3 ≤ (#(near (p i) (3*L)):ℝ) := by exact_mod_cast near_lower (p i) (le_refl L)
    exact (mul_le_mul_of_nonneg_right hc (sq_nonneg _)).trans hh
  have ht := (sum_le_sum (s := univ) fun i _ => hb i).trans
    (overlap (Q := 2*(3*L)+1) (fun i => near (p i) (3*L)) (by
      intro x
      convert h.sparse (3*L) x using 1
      apply congrArg Finset.card
      ext i
      simp only [mem_filter]) (fun x => f x ^ 2) fun _ => sq_nonneg _)
  rw [← mul_sum] at ht
  apply le_of_mul_le_mul_left _ (pow_pos hp 3)
  have hl : ((2*(3*L)+1:ℕ):ℝ) ≤ 7*L := by
    have := NeZero.pos L
    exact_mod_cast (show 2*(3*L)+1 ≤ 7*L by omega)
  refine ht.trans ?_
  change ((2*(3*L)+1:ℕ):ℝ) * square f ≤ _
  exact (mul_le_mul hl (test_square f) (square_pos f) (by positivity)).trans_eq (by ring)

end Sweep.Chain
