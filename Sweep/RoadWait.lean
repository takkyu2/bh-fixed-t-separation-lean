module

public import Sweep.RoadActive

/-! # Erasing arbitrarily many stays needs no enlargement of the spatial window -/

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


theorem Road.arc (h : B.Road C u v' l S ξ η) (e : B.Coupled C S s w)
    (hx : separation u (B.chart.site s) + 3 ≤ l)
    (ha : Arc (dial (B.rollReel ξ)) (activeFilm B) s v) :
    ∃ b, Arc (dial (C.rollReel η)) (activeFilm C) w b ∧
      B.Coupled C S (dial (B.rollReel ξ) v) (dial (C.rollReel η) b) := by
  induction ha with
  | start hs => exact ⟨w,.start ((h.active e (by omega)).mp hs),h.next e (by omega)⟩
  | pass ha hn ih =>
    obtain ⟨b,hb,r⟩ := ih
    have ht := (cubic_sep u (B.follows_edge s)).2
    rw [← book_wait (B.roll_follows ξ) ha] at ht
    exact ⟨_,hb.pass (mt (h.active r (by omega)).mpr hn),h.next r (by omega)⟩

theorem Road.returnPort (h : B.Road C u v' l S ξ η)
    (x : activeFilm B) (y : activeFilm C) (e : B.Coupled C S x y)
    (hx : separation u (B.chart.site x) + 3 ≤ l) :
    B.Coupled C S (reduced (dial (B.rollReel ξ)) _ x)
      (reduced (dial (C.rollReel η)) _ y) := by
  obtain ⟨he,ha⟩ := next_arrival (dial (B.rollReel ξ)) x.property
  obtain ⟨b,hb,r⟩ := h.arc e hx ha
  have ht := (cubic_sep u (B.follows_edge x)).2
  rw [← book_wait (B.roll_follows ξ) ha,Equiv.apply_symm_apply] at ht
  rw [Equiv.apply_symm_apply] at r
  have hp : Arrival (dial (C.rollReel η)) (activeFilm C) y (dial (C.rollReel η) b) :=
    ⟨(h.active r (by omega)).mp he, by rw [Equiv.symm_apply_apply]; exact hb⟩
  rw [hp.unique (next_arrival _ y.property)] at r
  exact r

end Mott.Book
