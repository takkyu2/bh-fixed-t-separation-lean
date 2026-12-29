module

public import Sweep.RoadWait

/-! # Both possible departures survive the change of volume -/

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


omit [Fintype τ] [DecidableEq τ] in
theorem left_near_right (i : B.Mark) (u : Site L) :
    separation u (B.chart.site (B.left i)) ≤ separation u (B.chart.site (B.right i)) + 1 ∧
    separation u (B.chart.site (B.right i)) ≤ separation u (B.chart.site (B.left i)) + 1 := by
  rw [B.left_site,B.right_site]
  exact cubic_sep u (cubicGraph_edge i.val.2.1)

theorem Sends.mates (h : B.Sends C u l S ξ η) (hp : Pairing S)
    (e : B.Coupled C S a b) (hx : separation u (B.chart.site a) ≤ l)
    (ha : Mate (smallCircuit B (B.rollReel ξ)) a z) :
    separation u (B.chart.site z) ≤ separation u (B.chart.site a) + 1 ∧
    ∃ w : activeFilm C, Mate (smallCircuit C (C.rollReel η)) b w ∧ B.Coupled C S z w := by
  let F := smallCircuit C (C.rollReel η)
  rcases ha with rfl | ⟨i,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
  · exact ⟨Nat.le_succ _,b,.inl rfl,e⟩
  · obtain ⟨j,hl,hr⟩ := h.gates i (.inl hx)
    have he : b = F.left j := Subtype.ext ((B.port_pair C hp e hl).mp rfl)
    exact ⟨(left_near_right i u).2,F.right j,.inr ⟨j,.inl ⟨he,rfl⟩⟩,hr⟩
  obtain ⟨j,hl,hr⟩ := h.gates i (.inr hx)
  have he : b = F.right j := Subtype.ext ((B.port_pair C hp e hr).mp rfl)
  exact ⟨(left_near_right i u).1,F.left j,.inr ⟨j,.inr ⟨he,rfl⟩⟩,hl⟩

theorem Road.may (h : B.Road C u v' l S ξ η)
    (e : B.Coupled C S a b) (f : B.Coupled C S z z')
    (hx : separation u (B.chart.site a) + 4 ≤ l)
    (ha : MayStep (smallCircuit B (B.rollReel ξ)) a z) :
    MayStep (smallCircuit C (C.rollReel η)) b z' := by
  rw [mate_step (B.floor_built _) (fun _ => false),B.floor_off] at ha
  obtain ⟨v,hv,rfl⟩ := ha
  obtain ⟨hd,w,hw,r⟩ := h.forward.mates h.sites e (by omega) hv
  rw [mate_step (C.floor_built _) (fun _ => false),C.floor_off]
  have hm := h.returnPort v w r (by omega)
  exact ⟨_,hw,Subtype.ext ((B.port_pair C h.sites hm f).mp rfl)⟩

end Mott.Book
