module

public import Sweep.TangentSite

/-! # Passing from slot potentials to source currents with a first difference correction -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Spatial
set_option synthInstance.maxSize 512


open Sweep.Chain
variable {T a b c : ℝ}

variable {X : Type} [Fintype X] {K : Matrix X X ℝ} {U V : X → ℝ}
variable {L : ℕ} [NeZero L] {s : X → Site L} {q : Axis → X → ℝ} {u v : Site L}


def offsetsL1 (s : X → Site L) (U : X → ℝ) (a : ℝ) (u : Site L) :=
  collectAt s (fun x => |U x - a|) u

omit [NeZero L] in
theorem negative_cost (s : X → Site L) (i : Axis)
    (hq : ∀ x, |q i x| ≤ 1) (ht : 0 ≤ T) (U : X → ℝ) (u : Site L) :
    |negativeFlux s q (fun x => huber T (U x)) i u| ≤ 2*T * offsetsL1 s U 0 u := by
  unfold negativeFlux offsetsL1 collectAt
  rw [mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
  have he : |min (q i x) 0| ≤ 1 :=
    abs_le.mpr ⟨le_min (abs_le.mp (hq x)).1 (by norm_num),(min_le_right _ _).trans zero_le_one⟩
  rw [abs_mul,sub_zero]
  exact (mul_le_of_le_one_left (abs_nonneg _) he).trans (huber_bound ht _)

omit [NeZero L] in
theorem mixed_eq (s : X → Site L) (i : Axis) (q : Axis → X → ℝ) (U : X → ℝ) (u : Site L) :
    mixedFlux s q U i u - (negativeFlux s q U i (ahead u i) - negativeFlux s q U i u) =
      collectAt s (fun x => q i x * U x) u := by
  rw [mixedFlux,show ∀ a b c : ℝ, a + b - (b-c) = a+c from fun _ _ _ => by ring]
  simp only [positiveFlux,negativeFlux,collectAt,← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [← add_mul]
  rcases le_total (q i x) 0 with he|he
  · rw [min_eq_left he,max_eq_right he,zero_add]
  rw [min_eq_right he,max_eq_left he,add_zero]

omit [NeZero L] in
theorem mixed_cost (s : X → Site L) (i : Axis)
    (hq : ∀ x, |q i x| ≤ 1) (ht : 0 ≤ T) (U : X → ℝ) (a : ℝ) (u : Site L) :
    |mixedFlux s q (fun x => huber T (U x)) i u - collectAt s (q i) u * huber T a -
      (negativeFlux s q (fun x => huber T (U x)) i (ahead u i) -
        negativeFlux s q (fun x => huber T (U x)) i u)| ≤ 2*T * offsetsL1 s U a u := by
  rw [sub_right_comm,mixed_eq]
  unfold offsetsL1 collectAt
  rw [sum_mul,← sum_sub_distrib,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
  rw [← mul_sub,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (hq x)).trans (huber_lip ht _ _)

end Mott.Spatial
