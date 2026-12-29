module

public import Sweep.RidgePairCost

/-! # An anchor outside the ball is charged to a truncated Green kernel -/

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

def outside (s : X → Site L) (R : ℕ) (g : X → ℝ) (x y : X) :=
  if R < separation (s x) (s y) then g x + g y else 0

def distant (K : Matrix X X ℝ) (s : X → Site L) (R : ℕ) (g : X → ℝ) (j k : ℕ) :=
  twoPoint (slow K) j k (outside s R g)

omit [NeZero L] in
theorem distant_pos (hk : Markov K) (s : X → Site L) (R : ℕ) {g : X → ℝ} (hg : ∀ x, 0 ≤ g x)
    (j k : ℕ) : 0 ≤ distant K s R g j k := by
  refine pair_nonneg hk.slow_markov (fun x y => ?_) _ _
  unfold outside
  split
  · exact add_nonneg (hg x) (hg y)
  exact le_rfl

omit [NeZero L] in
theorem distant_zero (K : Matrix X X ℝ) (s : X → Site L) (R : ℕ) (g : X → ℝ) (k : ℕ) :
    distant K s R g 0 k = 0 := by
  have he (x : X) : outside s R g x x = 0 := by
    rw [outside,show separation (s x) (s x) = 0 from sep_self _]
    simp
  simp [distant,twoPoint,Matrix.one_apply,ite_mul,he]

theorem Compare.distant_sum (h : Compare K s b Q) (hk : Markov K) (hs : UnitRange K s)
    (hd : L ≤ 2^D) (hr : 0 < R) {g : X → ℝ} (hg : ∀ x, 0 ≤ g x) (j : ℕ) :
    (∑ k ∈ range (window Q L), distant K s R g j k) ≤
      spaceCost Q D / R * (2 * ∑ x, g x) := by
  have hp := hk.slow_markov.pow j
  have he (x y : X) : (∑ k ∈ range (window Q L),
      (slow K^j) y x * (slow K^k) x y * outside s R g x y) ≤
        spaceCost Q D / R * (((slow K^j)ᵀ) x y * (g x+g y)) := by
    rw [← sum_mul,← mul_sum,Matrix.transpose_apply]
    have ht := space_nonneg Q D
    unfold outside
    split
    next hy =>
      rw [mul_comm ((slow K ^ j) y x)]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (h.off_diag hk hs hd hy.le hr le_rfl) (hp.1 y x)) (add_nonneg (hg x) (hg y))).trans_eq
          (by ring)
    rw [mul_zero]
    exact mul_nonneg (by positivity) (mul_nonneg (hp.1 y x) (add_nonneg (hg x) (hg y)))
  simp only [distant,twoPoint]
  rw [sum_comm,← hp.flip.ends g,mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [sum_comm,mul_sum]
  exact sum_le_sum fun y _ => he x y

end Sweep.Chain
