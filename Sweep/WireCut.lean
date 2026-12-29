module

public import Sweep.WireSection

/-! # Removing deterministic waits preserves section labels and exact returns -/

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

def cutEmbedding (hz : ∀ a, Z a ∈ B) : Fin p ↪ B :=
  ⟨fun a => ⟨Z a,hz a⟩,fun _ _ h => Z.injective (congrArg Subtype.val h)⟩

variable {f : Perm α}

theorem arc_split (hz : ∀ a, Z a ∈ B) (h : Arc f (levelSet Z) (Z a) x) :
    ∃ t : B, Arc (reduced f B) (levelSet (cutEmbedding hz)) (cutEmbedding hz a) t ∧
      Arc f B t x := by
  induction h with
  | start hi => exact ⟨_,.start (mem_levelSet _ a),.start (hz a)⟩
  | @pass y _ hy ih =>
    obtain ⟨t,ht,ht'⟩ := ih
    by_cases hm : f y ∈ B
    · have hc : Arrival f B t (f y) := ⟨hm,by rwa [symm_apply_apply]⟩
      have he : (reduced f B t).val = f y := (next_arrival f t.property).unique hc
      refine ⟨_,ht.pass ?_,by rw [he]; exact .start hm⟩
      intro hn
      obtain ⟨b,hb⟩ := from_levelSet hn
      exact hy (mem_image.mpr ⟨b,mem_univ _,(congrArg Subtype.val hb).trans he⟩)
    exact ⟨t,ht,ht'.pass hm⟩

theorem SectionMap.cut (h : SectionMap D Z σ u) (hb : D.Built) (ha : Active D B)
    (hz : ∀ a, Z a ∈ B) :
    SectionMap (compressed D hb ha) (cutEmbedding hz) σ (fun c x => u c x) where
  trail c x := by
    obtain ⟨t,ht,ht'⟩ := arc_split hz (h.trail c x)
    have he : t = x := Subtype.ext (ht'.stop x.property)
    exact he ▸ ht
  cross c a := by
    refine ⟨mem_levelSet _ _,?_⟩
    obtain ⟨t,ht,ht'⟩ := arc_split hz (h.cross c a).2
    have he : (compressed D hb ha).run c t = cutEmbedding hz (σ c a) :=
      Subtype.ext ((next_arrival (D.run c) t.property).unique ⟨hz _,ht'⟩)
    rw [← he,symm_apply_apply]
    exact ht

end Mott.Wind.Resolvent
