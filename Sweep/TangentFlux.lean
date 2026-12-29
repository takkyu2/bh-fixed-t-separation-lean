module

public import Sweep.TangentStep

/-! # Collecting incoming mass as the divergence of bond values -/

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


def collectAt (s : X → Site L) (f : X → ℝ) (u : Site L) :=
  ∑ x ∈ univ.filter (fun x => s x = u), f x

def positiveFlux (s : X → Site L) (q : Axis → X → ℝ) (f : X → ℝ) (i : Axis) (u : Site L) :=
  collectAt s (fun x => max (q i x) 0 * f x) u

def negativeFlux (s : X → Site L) (q : Axis → X → ℝ) (f : X → ℝ) (i : Axis) (u : Site L) :=
  collectAt s (fun x => min (q i x) 0 * f x) u

def mixedFlux (s : X → Site L) (q : Axis → X → ℝ) (f : X → ℝ) (i : Axis) (u : Site L) :=
  positiveFlux s q f i u + negativeFlux s q f i (ahead u i)

omit [NeZero L] in
theorem collect_flag (s : X → Site L) (f : X → ℝ) (u : Site L) :
    collectAt s f u = ∑ x, f x * flag (s x = u) := by
  rw [collectAt,sum_filter]
  refine sum_congr rfl fun x _ => ?_
  by_cases he : s x = u
  · rw [ite_eq_left he,flag_one he,mul_one]
  rw [ite_eq_right he,flag_zero he,mul_zero]

omit [NeZero L] in
theorem incoming_mixed (s : X → Site L) (q : Axis → X → ℝ) (f : X → ℝ) (u : Site L) :
    incoming (mixedFlux s q f) u =
    ∑ x, f x * ∑ i, arrival i u (s x) (q i x) := by
  simp only [incoming,mixedFlux,ahead_behind,positiveFlux,negativeFlux,collect_flag,
    ← sum_add_distrib,← sum_sub_distrib,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun i _ => by unfold arrival; ring

theorem move_sum (hl : 3 ≤ L) (hk : Markov K) (h : Cubic K s q) (x : X) (u : Site L) :
    ∑ i, arrival i u (s x) (q i x) =
      (∑ y, K x y * flag (s y = u)) - flag (s x = u) := by
  let A := ∑ i, arrival i u (s x) (q i x)
  have he : ∑ y, K x y * (A+flag (s x = u)) = ∑ y, K x y * flag (s y = u) := by
    refine sum_congr rfl fun y _ => ?_
    rcases (hk.1 x y).eq_or_lt with h₀|h₀
    · rw [← h₀,zero_mul,zero_mul]
    rw [show A = _ from on_arrival hl h h₀ u,sub_add_cancel]
  rw [← sum_mul,hk.2.1,one_mul] at he
  exact eq_sub_iff_add_eq.mpr he

end Mott.Spatial
