module

public import Sweep.RidgePrice
public import Sweep.RidgeAnchor
public import Sweep.RidgeTelescope

/-! # A nonnegative decomposition of each test insertion -/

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

def fixedPart (K : Matrix X X ℝ) (s : X → Site L) (q : X → ℝ) (f : Site L → ℝ)
    (h : ℕ) (c : ℝ) := Matrix.of fun x z =>
  |defect K q (f ∘ s) h x z| + c * walk K q h x z (fun t => t^2)

def pairPart (s : X → Site L) (D R h : ℕ) (f : Site L → ℝ) (c e : ℝ) (x y : X) :=
  256*R^2/c * scoreAt s D f x y + 2*h/e * (separation (s x) (s y):ℝ)^2 +
    512*h*e * outside s R (slopeAt s D f) x y

theorem Lift.envelope (hf : Lift K q (location s i) L) (hk : Markov K)
    (hs : UnitRange K s) (hd : L ≤ 2^D) (f : Site L → ℝ) (hh : h ≤ R)
    (hc : 0 < c) (he : 0 < e) (x y z : X) :
    |corrected K ((f ∘ s)*q) (originGauge s i f R) h x y z| ≤
      fixedPart K s q f h c x z + pairPart s D R h f c e x y * (slow K ^ h) x z := by
  have ht : corrected K ((f ∘ s)*q) (originGauge s i f R) h x y z =
      defect K q (f ∘ s) h x z + residual K q s i f R h y x z := by
    simp only [corrected,defect,residual,Function.comp_apply]
    ring
  rw [ht,fixedPart,Matrix.of_apply,add_assoc]
  refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
  have hm := (hk.slow_markov.pow h).1 x z
  have hp := score_pos s D f x y
  have hw := walk_pos hk q h x z (F := fun t => t^2) (fun _ => sq_nonneg _)
  rcases le_or_gt (separation (s x) (s y)) R with hn|hn
  · refine (hf.near_residual hk hs hd f hh hn hc z).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ hm))
    rw [pairPart,outside,ite_eq_right (not_lt.mpr hn),mul_zero,add_zero]
    exact le_add_of_nonneg_right (by positivity)
  refine (hf.far_residual hk hs hd f hh hn he z).trans (le_add_of_nonneg_of_le
    (mul_nonneg hc.le hw) ?_)
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ hm
  rw [pairPart,outside,ite_eq_left hn,farCost]
  change _ ≤ 256*R^2/c * scoreAt s D f x y + _ + 512*h*e * scoreAt s D f x y
  rw [add_assoc]
  exact le_add_of_nonneg_of_le (by positivity) (le_of_eq (by ring))

end Sweep.Chain
