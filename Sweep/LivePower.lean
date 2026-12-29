module

public import Sweep.LiveJoin

/-! # Joint bound for total self winding and arcs at any admissible uniform rate -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Wind.Resolvent
set_option synthInstance.maxSize 512

variable {α : Type} [Fintype α] {f g : Perm α} {x y z a b : α}
  {B P C : Finset α} {q d : α → ℝ}

variable {ι : Type} [Fintype ι] [DecidableEq ι] (D : Switches ι α)
  {i : ι} {c : Toss ι}


open Sweep.Chain

variable {L Q : ℕ} {r : ℝ}

open Spray

variable (S : Spray α)

theorem overhead_bound (hs : Covers D S) (q : α → ℝ) :
    (fair ι).law.eval (fun c => self q (D.run c)) ≤ overhead S * renewal D S q := by
  rw [renewal_eq D S hs,blend,Weighted.paired_eval,← Weighted.eval_mul]
  exact Weighted.eval_mono _ fun c _ => pin_discount S (D.run c) q

variable [NeZero L] {p : α → ℝ}

def geometricCost (r : ℝ) (L : ℕ) (q : α → ℝ) :=
  (blend ι S).eval (fun a => geometry D r L a.1 (kept D a) q)

theorem renewal_geometry (hs : Covers D S) (hb : D.Built)
    (hr : ∀ z, S.p z = r) (hp : 0 < r) (hu : r ≤ 1/2)
    (hl : 2 ≤ L) (hf : Lifted D q p L) :
    renewal D S q ≤ 4 * flow q univ ^ 2 + 3 * geometricCost D S r L q := by
  have hm : (blend ι S).eval (fun a => flow q (kept D a)^2) ≤
      2 * flow q univ ^ 2 + geometricCost D S r L q := by
    refine le_trans (Weighted.eval_mono _ ?_) (arc_geometry D S hs hb hr hp hu hl hf)
    exact fun a _ => le_add_of_nonneg_left (sum_nonneg fun _ _ => sq_nonneg _)
  have ht := (blend ι S).eval_mono (fun a _ =>
    joint_estimate D S hs hb (c := a.1) (P := marks a.2) rfl hr hp hu
      (fun z => (hf a.1 z).1) (L := L))
  rw [Weighted.eval_add,Weighted.eval_mul] at ht
  unfold geometricCost at *
  unfold renewal kept at *
  linarith only [hm,ht]

theorem self_geometry (hs : Covers D S) (hb : D.Built)
    (hr : ∀ z, S.p z = r) (hp : 0 < r) (hu : r ≤ 1/2)
    (hl : 2 ≤ L) (hf : Lifted D q p L) :
    (fair ι).law.eval (fun c => self q (D.run c)) ≤
      overhead S * (4 * flow q univ ^ 2 + 3 * geometricCost D S r L q) :=
  (overhead_bound D S hs q).trans (mul_le_mul_of_nonneg_left
    (renewal_geometry D S hs hb hr hp hu hl hf) (overhead_pos S).le)

end Mott.Wind.Resolvent
