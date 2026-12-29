module

public import Sweep.LiveComponent

/-! # Restriction of the averaged Green solution to isolated components -/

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

theorem exact_inverse {X : Type} [Fintype X] [DecidableEq X] {A R : Matrix X X ℝ}
    {u v : X → ℝ} (hr : Renew r A R) (ht : Tilt A r v u) : R *ᵥ v = u := by
  have he : (1 - r • A) *ᵥ u = v := by
    rw [sub_mulVec,one_mulVec,smul_mulVec]
    funext x
    rw [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,sub_eq_iff_eq_add]
    exact ht x
  rw [← he,mulVec_mulVec,hr.reverse,one_mulVec]

theorem leaving_restrict (hs : Covers D S) (hb : D.Built) (hc : mesh (D.run c) P = B)
    (hr : ∀ z, S.p z = r) (hi : Isolated D B C c) (q : α → ℝ) (hz : z ∈ C) :
    leaving D S B q z = leaving D S C q z := by
  have hm := mesh_invariant hi.2.1
  have ht : Tilt (live D C c)ᵀ (1-r) (datum C q) (datum C (leaving D S B q)) := by
    intro x
    have h := leaving_tilt D S hs hb hc hr q ⟨x,hi.1 x.property⟩
    unfold datum at h ⊢
    rw [live_transition D hb hm]
    rw [live_transition D hb hc,same_wire_inv D hb hi x.property] at h
    exact h
  have hv := (renewal_matrix D S hs hb hm hr).flip
  have he := (exact_inverse hv ht).symm.trans
    (exact_inverse hv (leaving_tilt D S hs hb hm hr q))
  exact congrFun he ⟨z,hz⟩

theorem bias_restrict (hs : Covers D S) (hb : D.Built) (hc : mesh (D.run c) P = B)
    (hr : ∀ z, S.p z = r) (hi : Isolated D B C c) (q : α → ℝ) (hz : z ∈ C) :
    biasIn D S B q z = biasIn D S C q z := by
  have h := leaving_restrict D S hs hb hc hr hi q hz
  rw [leaving_eq D S (portion_pos D S hs hc) q (hi.1 hz),
    leaving_eq D S (portion_pos D S hs (mesh_invariant hi.2.1)) q hz] at h
  exact add_right_cancel h

end Mott.Wind.Resolvent
