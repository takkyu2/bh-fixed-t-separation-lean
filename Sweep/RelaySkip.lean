module

public import Sweep.RelayCore

/-! # Locality is preserved when a single missed loop is restored -/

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

variable {P : Finset X} {P' : Finset Y} {l : ℕ}


theorem Boards.missing (h : Boards D E c d p q n R)
    (hb : Alike p k R (Wind.Resolvent.mesh (D.run c) P) (Wind.Resolvent.mesh (E.run d) P'))
    (hk : k ≤ n) (e : R x y) (hx : p x + m < k)
    (hz : x ∈ skipped D m c P) : y ∈ skipped E m d P' := by
  have hi := short_skipped D hz
  have hl := h.toRelay.loop_eq e (fun z hz => (h.left.span hz).trans
    ((Nat.add_le_add_left hi _).trans (hx.le.trans hk)))
  have ht : Alike p k R (Wind.Resolvent.mesh (D.run c) P ∪ loop (D.run c) x)
      (Wind.Resolvent.mesh (E.run d) P' ∪ loop (E.run d) y) := by
    intro z w r a
    rw [mem_union,mem_union,← hl,h.pair.thru_iff r,hb r a]
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hz
  have hs := h.fringe (add_one _ _ _) ht hk e hx
    (mem_sdiff.mpr ⟨mem_union_right _ (own _ _),h₂⟩)
  exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,
    mt (hb e (by omega)).mpr (mem_sdiff.mp h₁).2⟩,(mem_sdiff.mp hs).2⟩

theorem Boards.skipped (h : Boards D E c d p q n R)
    (hb : Alike p k R (Wind.Resolvent.mesh (D.run c) P) (Wind.Resolvent.mesh (E.run d) P'))
    (hk : k ≤ n) (hl : l + m < k) :
    Alike p l R (Wind.Resolvent.skipped D m c P) (Wind.Resolvent.skipped E m d P') := by
  intro x y e hx
  have := h.height e
  exact ⟨h.missing hb hk e (by omega),h.flip.missing (h.alike hb) hk e (by omega)⟩

end Mott.Spatial
