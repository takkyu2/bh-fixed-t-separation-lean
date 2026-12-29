module

public import Sweep.GroveSum

/-! # An upper bound for the mass of the spatial test function -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Spatial
set_option synthInstance.maxSize 512

open Wind Wind.Resolvent Sweep.Chain Patch
variable {X : Type} [Fintype X] {K : Matrix X X ℝ} {x y : X}
  {L j u t : ℕ} [NeZero L] {s : X → Site L} {o v : Site L}
  {r : Site L → ℕ} {f : X → ℝ} {F : Site L → ℝ}


theorem routes.square (h : routes K s r) (hf : readings s f F) (hr : ∀ o, r o ≤ t)
    (hw : width t ≤ L) : ∑ o, F o ^ 2 ≤ (width t:ℝ)^3 * Sweep.Chain.square f := by
  let U := fun o => vicinityAt s o t
  have hx (x : X) : #{o : Site L | x ∈ U o} ≤ width t ^ 3 := by
    refine (card_le_card ?_).trans (packed_sites hw (s x))
    intro o ho
    exact Tags.mem_ball.mpr ((sep_symm _ _).trans_le (mem_vicinityAt.mp (mem_filter.mp ho).2))
  rw [← Nat.cast_pow]
  refine le_trans (sum_le_sum ?_)
    (Sweep.Chain.overlap U hx (fun x => f x^2) (fun _ => sq_nonneg _))
  intro o _
  rw [← sub_zero (F o)]
  refine hf o _ _ fun z hz => ?_
  rw [sub_zero]
  obtain ⟨j,hj,⟨v,hv⟩,_⟩ := (h o).2.2.2
  have hu : z ∈ U o := mem_vicinityAt.mpr ((hz v).trans (hv.trans (hj.trans (hr o))))
  exact single_le_sum (fun x _ => sq_nonneg (f x)) hu

end Mott.Spatial
