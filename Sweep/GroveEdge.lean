module

public import Sweep.GroveLocal

/-! # Moving a test potential from slots to neighbouring lattice points -/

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


omit [NeZero L] in
theorem localChain.swing (h : localChain K s o u) (hk : Markov K) (f : X → ℝ)
    (hx : nearest s o x) (hy : separation o (s y) ≤ separation o (s x)+1) :
    (f x - f y)^2 ≤ maxSlope K s f o u := by
  obtain ⟨j,_,⟨z,hz⟩,he⟩ := h.2.2.2
  have ht := (hx z).trans hz
  exact h.price hk f (he x y (Nat.le_succ_of_le ht) (hy.trans (Nat.succ_le_succ ht)))

omit [NeZero L] in
theorem routes.slot (h : routes K s r) (hk : Markov K) (hf : readings s f F) (x : X) :
    (f x - F (s x))^2 ≤ maxSlope K s f (s x) (r (s x)) := by
  rw [sub_sq_comm]
  exact hf _ _ _ fun z hz => (h _).swing hk f hz (by simp)

omit [NeZero L] in
theorem routes.cross (h : routes K s r) (hk : Markov K) (f : X → ℝ)
    (ho : separation o v ≤ 1) (hx : nearest s o x) (hy : nearest s v y) :
    (f x - f y)^2 ≤ maxSlope K s f o (r o) + maxSlope K s f v (r v) := by
  rcases le_total (separation v (s y)) (separation o (s x)) with he|he
  · refine ((h _).swing hk f hx ?_).trans (le_add_of_nonneg_right (slope_pos hk _ _ _ _))
    exact (sep_triangle _ v _).trans ((Nat.add_le_add ho he).trans_eq (Nat.add_comm _ _))
  rw [sub_sq_comm]
  refine ((h _).swing hk f hy ?_).trans (le_add_of_nonneg_left (slope_pos hk _ _ _ _))
  exact (sep_triangle _ o _).trans ((Nat.add_le_add ((sep_symm v o).trans_le ho) he).trans_eq
    (Nat.add_comm _ _))

omit [NeZero L] in
theorem routes.edge (h : routes K s r) (hk : Markov K) (hf : readings s f F)
    (ho : separation o v ≤ 1) :
    (F o - F v)^2 ≤ maxSlope K s f o (r o) + maxSlope K s f v (r v) := by
  refine hf o _ _ fun x hx => ?_
  rw [sub_sq_comm]
  refine hf v _ _ fun y hy => ?_
  rw [sub_sq_comm]
  exact h.cross hk f ho hx hy

end Mott.Spatial
