module

public import Sweep.SpanRelay
public import Sweep.TileConnect

/-! # A deterministic sufficient condition for local communication -/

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


open Mott.Patch Mott.Spatial
variable [NeZero L] {u : ℕ}


omit [NeZero L] in
theorem agreement.reaches (hb : D.Built) (hc : mesh (D.run c) P = B)
    (ha : agreement D B s M r R o) (hr : r ≤ u) (hR : R ≤ u) :
    reaches D (corePart D M B) (fun z => separation o (s z)) u := by
  obtain ⟨x,hx,hp,hf⟩ := ha
  have hi := core_isolated D hc M
  refine ⟨r,hr,x,hx,hp,?_⟩
  intro z hz hq f hg
  let g := fun y => if y ∈ corePart D M B then f y else 0
  have hh : constantHere D B s o R g := by
    intro w y hy hw hd
    have he := sealed_step D hb hc (hi.all_settings hb hc) w hy hw
    simp only [g,he]
    split
    · rename_i h
      exact hg w y h (he.mpr h) (hd.trans hR)
    rfl
  simpa only [g,hx,hz,↓reduceIte] using hf z hz hq g hh

theorem closeGrid.spanned (hb : D.Built) (hc : mesh (D.run c) P = B)
    (ha : closeGrid D s Q M B) (hs : Crowded s Q) (hq : Q ≤ u) (hw : width (u+1) ≤ L)
    (o : Site L) : spanned D (corePart D M B) (fun z => separation o (s z)) u := by
  obtain ⟨r,R,hr,hR,hh⟩ := ha
  exact ⟨(packed_set hw hs (o:=o) (fun x h => (mem_filter.mp h).2)).trans
    (Nat.mul_le_mul_left _ hq), (hh o).reaches hb hc (hr.trans hq) (hR.trans hq)⟩

end Mott.Wind.Resolvent
