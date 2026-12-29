module

public import Sweep.LiveCost

/-! # Closed unions of connected components of a retained circuit -/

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


theorem mesh_invariant (h : ∀ z, f z ∈ C ↔ z ∈ C) : mesh f C = C := by
  refine subset_antisymm ?_ (marked _ _)
  intro z hz
  obtain ⟨x,hx,he⟩ := mem_mesh.mp hz
  exact follow hx he fun y => (h y).mpr

def Isolated (B C : Finset α) (c : Toss ι) :=
  C ⊆ B ∧ (∀ z, D.run c z ∈ C ↔ z ∈ C) ∧
  ∀ i, D.left i ∈ B → D.right i ∈ B → (D.left i ∈ C ↔ D.right i ∈ C)

omit [Fintype ι] in
theorem isolated_rest (hc : mesh (D.run c) P = B) (hi : Isolated D B C c) :
    Isolated D B (B \ C) c := by
  refine ⟨sdiff_subset,fun z => ?_,fun i hl hr => ?_⟩
  · rw [Finset.mem_sdiff,Finset.mem_sdiff,closed hc,hi.2.1]
  simp only [Finset.mem_sdiff,hl,hr,true_and,hi.2.2 i hl hr]

omit [Fintype ι] [Fintype α] in
theorem same_wire (hb : D.Built) (hi : Isolated D B C c) (hz : z ∈ C) :
    D.run (complement D B c) z = D.run (complement D C c) z := by
  rcases split_at D B z with hs|⟨i,hl,hr,he⟩
  · have ht : singleAt D C z := fun i h hh => hs i h ⟨hi.1 hh.1,hi.1 hh.2⟩
    rw [complement_single D hb c hs,complement_single D hb c ht]
  have hg := hi.2.2 i hl hr
  obtain ⟨hu,hv⟩ := complement_pair D hb c hl hr
  rcases he with rfl|rfl
  · rw [hu,(complement_pair D hb c hz (hg.mp hz)).1]
  rw [hv,(complement_pair D hb c (hg.mpr hz) hz).2]

omit [Fintype ι] in
theorem same_wire_inv (hb : D.Built) (hi : Isolated D B C c) (hz : z ∈ C) :
    (D.run (complement D B c)).symm z = (D.run (complement D C c)).symm z := by
  let y := (D.run (complement D C c)).symm z
  have hy : y ∈ C :=
    (complement_closed D hb (mesh_invariant hi.2.1) y).mp (by simpa [y] using hz)
  apply (D.run (complement D B c)).injective
  rw [Equiv.apply_symm_apply,same_wire D hb hi hy,Equiv.apply_symm_apply]

end Mott.Wind.Resolvent
