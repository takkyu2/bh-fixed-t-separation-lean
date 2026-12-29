module

public import Sweep.RidgeSplit

/-! # Factoring the envelope into one-position and two-position terms -/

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

theorem Lift.slot_split (hf : Lift K q (location s i) L) (hk : Markov K)
    (hs : UnitRange K s) (hd : L ≤ 2^D) (f : Site L → ℝ) (hh : h ≤ R)
    (hc : 0 < c) (he : 0 < e) (j k : ℕ) :
    |slot (slow K) j k (corrected K ((f ∘ s)*q) (originGauge s i f R) h)| ≤
      insertion (slow K) j k (fixedPart K s q f h c) +
        twoPoint (slow K) j (h+k) (pairPart s D R h f c e) := by
  refine (slot_abs hk.slow_markov (hf.envelope hk hs hd f hh hc he)).trans_eq ?_
  rw [slot_add _ _ _ (fun x _ z => fixedPart K s q f h c x z)
    (fun x y z => pairPart s D R h f c e x y * (slow K ^ h) x z),slot_fixed,slot_pair]

omit [NeZero L] in
theorem split_pair (K : Matrix X X ℝ) (s : X → Site L) (D R h j l : ℕ)
    (f : Site L → ℝ) (c e : ℝ) :
    twoPoint (slow K) j l (pairPart s D R h f c e) =
      256*R^2/c * twoPoint (slow K) j l (scoreAt s D f) +
      2*h/e * pairTravel K s j l +
      512*h*e * distant K s R (slopeAt s D f) j l := by
  simp only [pairPart,twoPoint,pairTravel,distant,mul_add,sum_add_distrib]
  simp only [mul_left_comm _ (256*R^2/c),mul_left_comm _ (2*h/e),mul_left_comm _ (512*h*e),
    ← mul_sum]

end Sweep.Chain
