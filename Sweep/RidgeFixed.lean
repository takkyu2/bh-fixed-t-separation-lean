module

public import Sweep.RidgeIntegrate

/-! # Heat smoothing of the single-interval terms -/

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

variable {q₃ : Axis → X → ℝ}

variable {k h H : ℕ} {e c B : ℝ}

theorem Compare.insert_bound (hc : Compare K s b Q) (hk : Markov K) (hs : Cubic K s q₃)
    (hd : L ≤ 2^D) (f : Site L → ℝ) (i : Axis) (hh : h ≤ window Q L)
    (he : 0 < c) (hp : 0 ≤ B) (hu : ∀ x y, (slow K ^ (k+j)) x y ≤ B) :
    insertion (slow K) j k (fixedPart K s (q₃ i) f h c) ≤
      ((h:ℝ)^2 + c*h) * (B * price s q₃ Q D f) := by
  let W := price s q₃ Q D f
  have ht : ∑ x, ∑ z, fixedPart K s (q₃ i) f h c x z ≤ ((h:ℝ)^2+c*h)*W := by
    simp only [fixedPart,Matrix.of_apply,sum_add_distrib,← mul_sum]
    have hv := ((hs.2 i).defect_bound hk hs.1 hd f h).trans
      (mul_le_mul_of_nonneg_left (price_ridge s q₃ Q D f) (sq_nonneg _))
    have hw := (hc.axis_walk hk q₃ i hh).trans
      (mul_le_mul_of_nonneg_left (price_journey s q₃ Q D f) (Nat.cast_nonneg _))
    rw [add_mul,mul_assoc c]
    exact add_le_add hv (mul_le_mul_of_nonneg_left hw he.le)
  have he' (x z) : 0 ≤ fixedPart K s (q₃ i) f h c x z := add_nonneg
    (abs_nonneg _) (mul_nonneg he.le (walk_pos hk _ _ _ _ fun _ => sq_nonneg _))
  rw [mul_left_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ht hp)
  simp only [insertion,mul_sum]
  exact sum_le_sum fun x _ => sum_le_sum fun z _ =>
    (mul_le_mul_of_nonneg_left (hu z x) (he' x z)).trans_eq (mul_comm _ _)

end Sweep.Chain
