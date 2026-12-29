module

public import Sweep.WireSection
public import Sweep.IsleStep

/-! # Correspondence between retained loops in two networks -/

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

def relay (Z : Fin p ↪ α) (v : Toss ι → β → Fin p) (c : Toss ι) (B : Finset α) :=
  univ.filter (fun z => Z (v c z) ∈ B)

omit [Fintype α] [DecidableEq ι] in
@[simp] theorem mem_relay : z ∈ relay Z v c B ↔ Z (v c z) ∈ B :=
  mem_filter.trans (and_iff_right (mem_univ _))

theorem stay (h : mesh (D.run c) P = B) (ha : (D.run c).SameCycle x y) :
    x ∈ B ↔ y ∈ B :=
  ⟨fun hx => follow hx ha (fun z => (closed h z).mpr),
   fun hy => follow hy ha.symm (fun z => (closed h z).mpr)⟩

namespace SectionMap
variable (h : SectionMap D Z σ u) (e : SectionMap E W σ v)
include h

theorem start_mem (hc : mesh (D.run c) P = B) (x : α) : Z (u c x) ∈ B ↔ x ∈ B :=
  stay hc (h.trail c x).same

include e

omit e in
theorem paired_mem (hc : mesh (D.run c) P = B) (he : v c z = u c x) :
    z ∈ relay Z v c B ↔ x ∈ B := by
  rw [mem_relay,he,h.start_mem hc]

theorem linked (hc : mesh (D.run c) P = B) (x : α) :
    W (u c x) ∈ relay Z v c B ↔ x ∈ B := by
  rw [mem_relay,e.origin,h.start_mem hc]

theorem relay_mesh (hc : mesh (D.run c) P = B) :
    mesh (E.run c) (relay Z v c B) = relay Z v c B := by
  apply mesh_invariant
  intro z
  rw [mem_relay,mem_relay]
  rcases e.advance c z with hz|hz
  · rw [hz]
  rw [hz]
  exact (stay hc (h.cross c _).same).symm

theorem relay_back (hc : mesh (D.run c) P = B) :
    relay W u c (relay Z v c B) = B := by
  ext x
  rw [mem_relay,h.linked e hc]

theorem live (hc : mesh (D.run c) P = B) (z : β) :
    Live (E.run c) (relay Z v c B) z ↔ Z (v c z) ∈ B := by
  rw [← mem_mesh,h.relay_mesh e hc,mem_relay]

theorem projected (hc : mesh (D.run c) P = B)
    (hn : ∀ i, u c (D.left i) ≠ u c (D.right i))
    (ht : Isolated E (relay Z v c B) T c) :
    Isolated D B (relay W u c T) c := by
  have hh := mesh_invariant ht.2.1
  refine ⟨fun x hx => (h.linked e hc x).mp (ht.1 (mem_relay.mp hx)),
    closed (e.relay_mesh h hh),?_⟩
  intro i hl hr
  rcases h.arms e (hn i) with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · rw [mem_relay,mem_relay,← h₁,← h₂,e.start_mem hh,e.start_mem hh]
    exact ht.2.2 i ((h.paired_mem hc h₁).mpr hl) ((h.paired_mem hc h₂).mpr hr)
  rw [mem_relay,mem_relay,← h₁,← h₂,e.start_mem hh,e.start_mem hh]
  exact (ht.2.2 i ((h.paired_mem hc h₁).mpr hr) ((h.paired_mem hc h₂).mpr hl)).symm

end SectionMap

end Mott.Wind.Resolvent
