module

public import Sweep.CoverRestrict

/-! # Identifying the total contact count with the number of cross-arc inputs -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Wind.Resolvent
set_option synthInstance.maxSize 512

variable {α β ι : Type} [Fintype α] [Fintype β] [DecidableEq ι] {p : ℕ}
  {D : Switches ι α} {E : Switches ι β} {Z : Fin p ↪ α} {W : Fin p ↪ β}
  {σ : Toss ι → Wiring p} {u : Toss ι → α → Fin p} {v : Toss ι → β → Fin p}
  {x y : α} {z w : β} {a b : Fin p} {i : ι} {c d : Toss ι}
  {B C P : Finset α} {A T : Finset β}

open Sweep.Chain

variable {L Q J R r M : ℕ} {s : α → Site L} {q₃ : Axis → α → ℝ} {o : Site L}
  {f : α → ℝ} {U : Finset C}


open Mott.Patch
variable {A₁ : Finset α} {h m n k : ℕ} {p₁ p₂ : Site L}

variable {H K : ℕ} {v₁ v₂ : Site L} {l : Site L → α}



variable {F : ℕ} {u : α}


def rim (D : Switches ι α) (P : Finset α) (c : Toss ι) (x : α) :=
  let I := shard (D.run c) P x
  I.filter fun y => mate D y ∈ mesh (D.run c) P ∧ mate D y ∉ I

def rims (D : Switches ι α) (P : Finset α) (c : Toss ι) :=
  P.biUnion (rim D P c)

theorem rim_size (hb : D.Built) (hx : x ∈ P) (c : Toss ι) :
    (#(rim D P c x):ℝ) = ∑ y ∈ P, touchTable D P c x y := by
  let I := shard (D.run c) P x
  let B := mesh (D.run c) P
  have hi : I ⊆ B := shard_subset _ _ _
  refine add_right_cancel (show _ + selfTouch D P c x = _ + selfTouch D P c x from ?_)
  rw [touch_line_sum D hb hx c]
  change (#(I.filter fun y => mate D y ∈ B ∧ mate D y ∉ I):ℝ) + bridges D I I =
    bridges D B I
  rw [bridges_card,bridges_card,← Nat.cast_add]
  congr 1
  have ht : Disjoint (I.filter fun y => mate D y ∈ B ∧ mate D y ∉ I)
      (I.filter fun y => mate D y ∈ I) :=
    disjoint_left.mpr fun _ h k => (mem_filter.mp h).2.2 (mem_filter.mp k).2
  rw [← card_union_of_disjoint ht]
  congr 1
  ext z
  simp only [mem_union,mem_filter]
  exact ⟨by rintro (h|h); exact ⟨h.1,h.2.1⟩; exact ⟨h.1,hi h.2⟩, fun h =>
    if hz : mate D z ∈ I then .inr ⟨h.1,hz⟩ else .inl ⟨h.1,h.2,hz⟩⟩

theorem rims_size (hb : D.Built) (P : Finset α) (c : Toss ι) :
    (#(rims D P c):ℝ) = touchMass D P c := by
  have hd : (P : Set α).PairwiseDisjoint (rim D P c) := by
    intro x hx y hy h
    exact (span_separate (D.run c) P P hx hy h).mono (filter_subset _ _) (filter_subset _ _)
  rw [rims,card_biUnion hd,Nat.cast_sum]
  exact sum_congr rfl fun _ hx => rim_size hb hx c

end Mott.Wind.Resolvent
