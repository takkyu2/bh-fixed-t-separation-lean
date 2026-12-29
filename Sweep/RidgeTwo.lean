module

public import Sweep.RidgeFixed

/-! # Two-point terms for a single distinguished interval -/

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

theorem Compare.double_bound (hc : Compare K s b Q) (hk : Markov K) (hs : Cubic K s q₃)
    (D R h : ℕ) (f : Site L → ℝ) (hn : j+l ≤ window Q L)
    (hw : 0 < c) (he : 0 < e) (hp : 0 ≤ B)
    (hu : ∀ k, j+l ≤ 2*k+1 → ∀ x y, (slow K^k) x y ≤ B) :
    twoPoint (slow K) j l (pairPart s D R h f c e) ≤
      (512*R^2/c + 2*h/e*((j+l:ℕ):ℝ)) * (B * price s q₃ Q D f) +
      512*h*e * distant K s R (slopeAt s D f) j l := by
  rw [split_pair]
  refine add_le_add ?_ le_rfl
  have ht := (pair_ends (slow K) (j := j) (k := l) (slopeAt s D f)
    (fun _ => slope_pos _ _ _) (fun x => hu (j+l) (by omega) x x)).trans
      (mul_le_mul_of_nonneg_left (price_slope s q₃ Q D f) (by positivity))
  have hv := (hc.pair_bound hk hs hn hp hu).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (price_journey s q₃ Q D f) (Nat.cast_nonneg _)) hp)
  exact (add_le_add (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 256*(R:ℝ)^2/c))
    (mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ 2*(h:ℝ)/e))).trans_eq (by ring)

def blockCost (H R T c e : ℝ) := H^2 + c*H + (512*R^2/c + 2*H/e*T)

theorem block_pos {W R T : ℝ} (hw : 0 ≤ W) (ht : 0 ≤ T) (hc : 0 ≤ c) (he : 0 ≤ e) :
    0 ≤ blockCost W R T c e := by unfold blockCost; positivity

theorem block_mono {v w t u R : ℝ} (hv : 0 ≤ v) (ht : 0 ≤ t) (hc : 0 < c) (he : 0 < e)
    (hw : v ≤ w) (hu : t ≤ u) : blockCost v R t c e ≤ blockCost w R u c e := by
  have := hv.trans hw
  unfold blockCost
  gcongr

end Sweep.Chain
