module

public import Sweep.RelayZone

/-! # Transport of a loop contained in a matched region -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Spatial
set_option synthInstance.maxSize 512

open Wind Wind.Resolvent Sweep.Chain
variable {X Y : Type} {R : X → Y → Prop} {x z : X} {y w : Y}
  {A B : Finset X} {A' B' : Finset Y} {n m k : ℕ}

variable {ι κ : Type} [DecidableEq ι] [DecidableEq κ]
  {D : Switches ι X} {E : Switches κ Y} {c : Toss ι} {d : Toss κ}
  {p : X → ℕ} {q : Y → ℕ}

variable [Fintype X] [Fintype Y]


theorem Gentle.span (h : Gentle D p) (hz : z ∈ loop (D.run c) x) :
    p z ≤ p x + #(loop (D.run c) x) := by
  let A := loop (D.run c) x
  have hh : range (p z - p x) ⊆ A.image (fun a => p a - p x) := by
    intro j hj
    have hj := mem_range.mp hj
    by_contra he
    have hv : z ∈ A ∧ p z - p x ≤ j := by
      refine follow (A := fun a => a ∈ A ∧ p a - p x ≤ j)
        ⟨own _ _,by omega⟩ (mem_loop.mp hz) ?_
      rintro a ⟨ha,hu⟩
      have hn : p a - p x ≠ j := fun h => he (mem_image.mpr ⟨a,ha,h⟩)
      have ht := (h c a).1
      exact ⟨(loop_closed (listed _ x) _).mpr ha,by omega⟩
    exact (not_le.mpr hj) hv.2
  have hm : p z - p x ≤ #(loop (D.run c) x) :=
    (card_range _).symm.trans_le ((card_le_card hh).trans card_image_le)
  omega

theorem Relay.loop_eq (h : Relay D E c d p q n R) (e : R x y)
    (hc : ∀ a ∈ loop (D.run c) x, p a ≤ n) :
    thru R (loop (D.run c) x) = loop (E.run d) y := by
  let A := loop (D.run c) x
  let B := loop (E.run d) y
  have hl (a) (ha : a ∈ A) := (loop_closed (listed (D.run c) x) a).mpr ha
  have hr (a b) (ha : a ∈ A) (r : R a b) : R (D.run c a) (E.run d b) := by
    obtain ⟨w,hw⟩ := h.here _ (hc _ (hl a ha))
    exact ((h.step r hw).mp rfl).symm ▸ hw
  apply subset_antisymm
  · intro b hb
    obtain ⟨a,ha,r⟩ := thru_mem.mp hb
    have he : a ∈ A ∧ ∃ b ∈ B, R a b := by
      refine follow (A := fun u => u ∈ A ∧ ∃ v ∈ B, R u v)
        ⟨own _ _,y,own _ _,e⟩ (mem_loop.mp ha) ?_
      rintro u ⟨hu,v,hv,s⟩
      exact ⟨hl _ hu,_,(loop_closed (listed _ y) _).mpr hv,hr u v hu s⟩
    obtain ⟨v,hv,h'⟩ := he.2
    exact (h.pair h' r).mp rfl ▸ hv
  intro v hv
  refine follow ((h.pair.thru_iff e).mpr (own _ _)) (mem_loop.mp hv) ?_
  intro b hb
  obtain ⟨a,ha,r⟩ := thru_mem.mp hb
  exact thru_mem.mpr ⟨_,hl _ ha,hr a b ha r⟩

end Mott.Spatial
