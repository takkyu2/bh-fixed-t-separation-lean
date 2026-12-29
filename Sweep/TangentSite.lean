module

public import Sweep.TangentFlux

/-! # An interior inequality for the clipped gradient, localized in space -/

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


theorem flux_identity (hl : 3 ≤ L) (hk : Markov K) (h : Cubic K s q)
    (f : X → ℝ) (u : Site L) :
    collectAt s (Kᵀ *ᵥ f) u - collectAt s f u = incoming (mixedFlux s q f) u := by
  rw [incoming_mixed,collect_flag,collect_flag]
  simp only [move_sum hl hk h _ u,mul_sub,sum_sub_distrib]
  congr 1
  simp only [mulVec,dotProduct,transpose_apply,mul_sum,sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

def clippedCost (K : Matrix X X ℝ) (s : X → Site L) (T : ℝ) (U : X → ℝ) (u : Site L) :=
  collectAt s (receivedCost K (fun x => clipAt T (U x))) u

def imbalance (K : Matrix X X ℝ) (s : X → Site L) (U : X → ℝ) (u : Site L) :=
  collectAt s (fun x => |balanceAt K U x|) u

omit [NeZero L] in
theorem clipped_nonneg (hk : Markov K) (s : X → Site L) (T : ℝ) (U : X → ℝ) (u : Site L) :
    0 ≤ clippedCost K s T U u :=
  sum_nonneg fun _ _ => received_nn hk _ _

theorem clipped_bound (hl : 3 ≤ L) (hk : Markov K) (h : Cubic K s q)
    (ht : 0 ≤ T) (U : X → ℝ) (u : Site L) :
    clippedCost K s T U u ≤ incoming (mixedFlux s q (fun x => huber T (U x))) u +
      2*T*imbalance K s U u := by
  rw [← flux_identity hl hk h,clippedCost,imbalance]
  simp only [collectAt,mul_sum,← sum_sub_distrib,← sum_add_distrib]
  exact sum_le_sum fun x _ => tangent_gap hk ht U x

end Mott.Spatial
