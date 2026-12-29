module

public import Sweep.MarkCurve

/-! # Embedding every active-switch circuit in its physical torus -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Wind.Resolvent
set_option synthInstance.maxSize 512

variable {τ : Type} {L K n m p d : ℕ} {r w h ε : ℝ}
variable [NeZero K] (B : Book τ L K n m p d)
variable [NeZero p] [Fintype τ] [DecidableEq τ] {π : Reel p n m}

omit [Fintype τ] in
theorem film_embedded (h : B.chart.Follows π) :
    Embedded (B.contacts.circuit π) B.chart.site (disp B) := by
  refine ⟨fun c z => ?_,fun i => disp_lifted B h i⟩
  rw [Contacts.circuit_run,B.contacts.change_follows c h]
  have ht := (cubic_sep (B.chart.site z) (B.follows_edge z)).2
  rwa [sep_self,zero_add] at ht

theorem active_embedding (h : B.chart.Follows π) :
    Embedded (compressed (B.contacts.circuit π) (B.contacts.built _) (active_contacts B π))
      (place B.chart.site (activeFilm B)) (currents (disp B) (activeFilm B)) := by
  refine compressed_embedded _ (B.contacts.built _) (active_contacts B π) (film_embedded B h) ?_
  intro c z hz
  change B.chart.site ((B.contacts.circuit π).run c z) = B.chart.site z
  rw [Contacts.circuit_run,B.contacts.change_follows c h,off_movie B hz]

end Mott.Wind.Resolvent
