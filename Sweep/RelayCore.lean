module

public import Sweep.RelaySeal

/-! # The core and its complement are locally testable after a cutoff -/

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


structure Boards (D : Switches ι X) (E : Switches κ Y) (c : Toss ι) (d : Toss κ)
    (p : X → ℕ) (q : Y → ℕ) (n : ℕ) (R : X → Y → Prop)
    : Prop extends Relay D E c d p q n R where
  built : D.Built
  built' : E.Built
  tight : Tight D c p
  tight' : Tight E d q

theorem Boards.flip (h : Boards D E c d p q n R) : Boards E D d c q p n (Flip R) :=
  ⟨h.toRelay.flip,h.built',h.built,h.tight',h.tight⟩

theorem Boards.fringe (h : Boards D E c d p q n R)
    (ha : Wind.Resolvent.mesh (D.run c) P = B)
    (hb : Alike p k R B B') (hk : k ≤ n) (e : R x y) (hx : p x + m < k)
    (hz : x ∈ B \ corePart D m B) : y ∈ B' \ corePart E m B' := by
  have h₁ := (mem_sdiff.mp hz).1
  have hi := isle_card D hz
  have hs (z) (hv : z ∈ isle D B x) : p z < k :=
    (h.tight (mesh_invariant (closed ha)) h₁ hv).trans_lt
      ((Nat.add_le_add_left hi _).trans_lt hx)
  have he := h.sealed h.built h.built' ha (isle_sealed D h.built ha x) hb hk hs
  have hc := h.pair.thru_card (fun z hv => h.here z ((hs z hv).le.trans hk))
  refine mem_sdiff.mpr ⟨(hb e (by omega)).mp h₁,fun ht => ?_⟩
  exact not_lt.mpr (hc.trans_le hi) ((mem_filter.mp ht).2 _ he
    ((h.pair.thru_iff e).mpr (at_isle D h₁)))

theorem Boards.core (h : Boards D E c d p q n R)
    (ha : Wind.Resolvent.mesh (D.run c) P = B)
    (ha' : Wind.Resolvent.mesh (E.run d) P' = B')
    (hb : Alike p k R B B') (hk : k ≤ n) (hl : l + m < k) :
    Alike p l R (corePart D m B) (corePart E m B') := by
  intro x y e hx
  have hy := h.height e
  have hh := hb e (by omega)
  constructor
  · intro hu
    by_contra hv
    have ht := h.flip.fringe ha' (h.alike hb) hk e (by omega)
      (mem_sdiff.mpr ⟨hh.mp (core_subset D _ _ hu),hv⟩)
    exact (mem_sdiff.mp ht).2 hu
  intro hv
  by_contra hu
  have ht := h.fringe ha hb hk e (by omega)
    (mem_sdiff.mpr ⟨hh.mpr (core_subset E _ _ hv),hu⟩)
  exact (mem_sdiff.mp ht).2 hv

end Mott.Spatial
