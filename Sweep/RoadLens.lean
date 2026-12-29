module

public import Sweep.RoadMate

/-! # A spatial neighbourhood suffices independently of the time mesh and winding numbers -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Book
set_option synthInstance.maxSize 512

variable {τ : Type} {L K n m p d : ℕ} [NeZero K]
  {B : Book τ L K n m p d} {π ρ : Reel p n m}
  {s v : Port p n m} {x y : Site L} {t : Stamp n m}

open Wind Wind.Resolvent

variable {M p' : ℕ} {C : Book τ M K n m p' d}
  {w : Port p' n m} {ξ : Noise L K n m} {η : Noise M K n m}

open Spatial
variable [NeZero p] [NeZero p'] {u : Site L} {v' : Site M}
  {S : Site L → Site M → Prop} {l r : ℕ}

variable [Fintype τ]

variable [DecidableEq τ] {a z : activeFilm B} {b z' : activeFilm C}


def RoadLink (B : Book τ L K n m p d) (C : Book τ M K n m p' d)
    (S : Site L → Site M → Prop) (u : Site L) (r : ℕ)
    (a : activeFilm B) (b : activeFilm C) :=
  B.Coupled C S a b ∧ separation u (B.chart.site a) ≤ r

theorem Road.lens (h : B.Road C u v' l S ξ η) (hr : r+4 ≤ l)
    {o : Site L} {o' : Site M} (ho : S (u+o) (v'+o')) :
    Lens (smallCircuit B (B.rollReel ξ)) (smallCircuit C (C.rollReel η))
      (fun _ => false) (fun _ => false) B.floorSite C.floorSite B.floorStep C.floorStep
      u o v' o' r (B.RoadLink C S u r) := by
  have h₁ := B.floor_embedded (B.roll_follows ξ)
  have h₂ := C.floor_embedded (C.roll_follows η)
  have hp := B.port_pair C h.sites
  refine ⟨⟨⟨?_,?_,?_,?_,?_,?_,gentle_at h₁ _,gentle_at h₂ _⟩,
    B.floor_built _,C.floor_built _,tight_at (B.floor_built _) h₁ _ _,
      tight_at (C.floor_built _) h₂ _ _⟩,?_,?_⟩
  · exact fun _ _ _ _ e f => Subtype.ext_iff.trans ((hp e.1 f.1).trans Subtype.ext_iff.symm)
  · intro a ha
    change separation u (B.chart.site a) ≤ r at ha
    obtain ⟨w,e⟩ := h.forward.ports a (by omega)
    exact ⟨⟨w,(h.active e (by omega)).mp a.property⟩,e,ha⟩
  · intro b hb
    change separation v' (C.chart.site b) ≤ r at hb
    obtain ⟨s,e⟩ := h.reverse.ports b (by omega)
    exact ⟨⟨s,(h.rev.active e (by omega)).mp b.property⟩,e.rev,
      (h.dist e.2.1).trans_le hb⟩
  · exact fun _ _ e => h.dist e.1.2.1
  · rintro a b z w ⟨e,ha⟩ ⟨f,_⟩
    rw [B.floor_off,C.floor_off]
    exact Subtype.ext_iff.trans ((hp (h.returnPort a b e (by omega)) f).trans Subtype.ext_iff.symm)
  · rintro a b z w ⟨e,ha⟩ ⟨f,_⟩
    have := h.dist e.2.1
    exact ⟨h.may e f (by omega), h.rev.may e.rev f.rev (by omega)⟩
  · exact fun _ _ e => congrArg flag (propext (h.sites e.1.2.1 ho))
  · rintro a b ⟨e,ha⟩ i
    exact congrFun (congrArg Prod.fst (h.forward.out e (by omega)).2) i

theorem Road.field (h : B.Road C u v' l S ξ η) {k m₀ j : ℕ} (hr : k+m₀+1+j+4 ≤ l)
    {o : Site L} {o' : Site M} (ho : S (u+o) (v'+o')) (r : ℝ) (b : LocalTerm) (i : Axis) :
    B.rollField m₀ k j r b i o ξ u = C.rollField m₀ k j r b i o' η v' :=
  (h.lens hr ho).approx le_rfl r b i

end Mott.Book
