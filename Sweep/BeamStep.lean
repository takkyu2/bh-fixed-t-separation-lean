module

public import Sweep.CanvasBound

/-! # Recovering small increments along either orientation of a local chain -/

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

open Wind Wind.Resolvent Patch
variable {h t j R : ℕ} {x y : X} {δ : ℝ} {r : Site L → ℕ}


omit [NeZero L] in
theorem received_one (hk : Markov K) (s : X → Site L) (U : X → ℝ) (x y : X) :
    K x y * (U x-U y)^2 ≤ collectAt s (receivedCost K U) (s y) := by
  refine le_trans ?_ (single_le_sum (f:=receivedCost K U)
    (fun z _ => received_nn hk U z) (mem_filter.mpr ⟨mem_univ y,rfl⟩))
  exact single_le_sum (f:=fun z => K z y * (U z-U y)^2)
    (fun _ _ => mul_nonneg (hk.1 _ _) (sq_nonneg _)) (mem_univ x)

omit [NeZero L] in
theorem junction (hs : UnitRange K s)
    (he : Next K 2 (vicinityAt s u (t+1)) x y) :
    separation u (s x) ≤ t+2 := by
  have hy := mem_vicinityAt.mp he.1
  refine (sep_triangle _ (s y) _).trans ((Nat.add_le_add hy (show separation (s y) (s x) ≤ 1 from ?_)).trans (by omega))
  by_cases h : 0 < K x y
  · exact (sep_symm _ _).trans_le (hs _ _ h)
  exact hs _ _ (by have hh := he.2; norm_num at hh; linarith)

omit [NeZero L] in
theorem step_cost (hk : Markov K) (hs : UnitRange K s)
    (he : Next K 2 (vicinityAt s u (t+1)) x y)
    (hd : 0 ≤ δ)
    (hc : ∀ v, separation u v ≤ t+2 → collectAt s (receivedCost K U) v ≤ δ^2) :
    |U x-U y| ≤ 2*δ := by
  rw [← sq_le_sq₀ (abs_nonneg _) (by positivity),sq_abs]
  have hx := (received_one hk s U y x).trans (hc _ (junction hs he))
  have hy := (received_one hk s U x y).trans (hc _ ((mem_vicinityAt.mp he.1).trans
    (Nat.le_succ _)))
  rw [sub_sq_comm] at hx
  have ht := le_mul_of_one_le_left (sq_nonneg (U x-U y)) he.2
  push_cast at ht
  linarith only [ht,hx,hy]

end Mott.Spatial
