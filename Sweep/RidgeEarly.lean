module

public import Sweep.RidgeHead

/-! # The entire low-time packet in the negative Sobolev norm -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Sweep.Chain
set_option synthInstance.maxSize 512

variable {X : Type} [Fintype X] {K A : Matrix X X ℝ}
  {x y : X} {u v : X → ℝ} {n m j : ℕ}

variable {L Q : ℕ} [NeZero L] {s : X → Site L} {b : Site L → X}

open Current
open Mott (separation sep_triangle sep_symm sep_self ringSep ringSep_triangle)
variable {R D t l r : ℕ} {i : Axis} {q : X → ℝ} {v₀ : Site L → ℝ}

variable [DecidableEq X]

variable {q₃ : Axis → X → ℝ} {S : Finset ℕ} {z : ℕ} {d : ℝ} {M : Matrix X X ℝ}

def immediate (Q D n : ℕ) := 4 * ((n:ℝ)^2)^2 * multiplier Q D

theorem Compare.early (hc : Compare K s b Q) (hk : Markov K) (hs : Cubic K s q₃)
    (hd : L ≤ 2^D) (hn : 1 ≤ n) (hl : n ≤ L) (hS : ∀ j ∈ S, j+1 < n)
    {a : ℕ → ℝ} (ha : ∀ j ∈ S, |a j| ≤ 1) (i : Axis) :
    normCost s (packet K (q₃ i) S a) ≤ immediate Q D n * Fintype.card X := by
  have hp := multiplier_pos D hc.1
  refine le_trans (from_tests s _ (a := (n:ℝ)^2 * Fintype.card X)
    (mul_pos (by positivity : 0 < (n:ℝ)^2) hp) ?_) (le_of_eq (by unfold immediate; ring))
  intro f
  refine (packet_test ha K _ (f ∘ s)).trans ?_
  have ht := sum_le_sum (s := S) fun j hj =>
    ((hs.2 i).early hk hs.1 hd ((hS j hj).trans_le hl) f).trans
      (mul_le_mul_of_nonneg_right (show (j:ℝ)+1 ≤ n by exact_mod_cast (hS j hj).le)
        (sum_nonneg fun _ _ => ridge_pos _ _ _ _))
  have hc' : #S ≤ n := (card_le_card (t := range n) fun j hj =>
    mem_range.mpr (by have := hS j hj; omega)).trans_eq (card_range _)
  rw [sum_const,nsmul_eq_mul] at ht
  have he : ∑ x, ridge s D f x ≤ Fintype.card X + multiplier Q D * testSize f := by
    simp only [ridge,sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,mul_one]
    rw [multiplier,mul_assoc (Q:ℝ)]
    exact add_le_add le_rfl ((hc.2.1.sum (slope D f) (slope_pos D f)).trans
      (mul_le_mul_of_nonneg_left (slope_sum D f) (Nat.cast_nonneg _)))
  exact ht.trans ((mul_le_mul (Nat.cast_le.mpr hc') (mul_le_mul_of_nonneg_left he
    (Nat.cast_nonneg _)) (mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun _ _ => ridge_pos _ _ _ _))
      (Nat.cast_nonneg _)).trans_eq (by ring))

end Sweep.Chain
