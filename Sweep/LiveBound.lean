module

public import Sweep.LiveGeometry

/-! # Pointwise geometric estimate and application to the true arc displacements -/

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

variable [NeZero L] {p : α → ℝ}

theorem residual_bound (hs : Covers D S) (hb : D.Built) (hc : mesh (D.run c) P = B)
    (hr : ∀ z, S.p z = r) (hp : 0 < r) (hu : r ≤ 1/2)
    (hl : 2 ≤ L) (hf : Lifted D q p L) :
    residualCost D S q B ≤ 2 * flow q univ ^ 2 + geometry D r L c B q := by
  have hq (z : α) := (hf c z).1
  rw [← sub_le_iff_le_add']
  refine le_csInf (show (costs D r L c B q).Nonempty from ⟨worst r B,.inl rfl⟩) ?_
  rintro y (rfl|⟨Q,hg,rfl⟩|⟨C,Q,s,b,_,hi,hg,hk,rfl⟩)
  · exact sub_le_iff_le_add'.mpr (residual_worst D S hs hb hc hr hp (by linarith) hq)
  · exact (sub_le_self _ (by positivity)).trans (small_estimate D S hs hb hc hg hq)
  obtain ⟨φ,he,ht⟩ := hg
  have hm := mesh_invariant hi.2.1
  have ha := residual_estimate D S hs hb hm hr hp hu hl
    (hk.compare (live_markov D hb hm)) hf
  have hb' := gauge_bound D S hs hb (mesh_invariant (isolated_rest D hc hi).2.1) he ht hq
  rw [residual_isolate D S hs hb hc hr hi he,smallCost]
  linarith only [ha,hb']

theorem arc_geometry (hs : Covers D S) (hb : D.Built)
    (hr : ∀ z, S.p z = r) (hp : 0 < r) (hu : r ≤ 1/2)
    (hl : 2 ≤ L) (hf : Lifted D q p L) :
    ((blend ι S).eval fun a =>
      arcPower (D.run a.1) (marks a.2) q + flow q (kept D a)^2) ≤
      2 * flow q univ ^ 2 +
      (blend ι S).eval (fun a => geometry D r L a.1 (kept D a) q) := by
  have ht : (blend ι S).eval (fun _ => 2 * flow q univ ^ 2) = 2 * flow q univ ^ 2 := by
    rw [blend,Weighted.paired_eval]
    simp only [Weighted.eval_const,total,Coins.total,mul_one]
  rw [identity_cost D S hs,← ht,← Weighted.eval_add]
  exact Weighted.eval_mono _ fun a _ =>
    residual_bound D S hs hb (P := marks a.2) (c := a.1) rfl hr hp hu hl hf

end Mott.Wind.Resolvent
