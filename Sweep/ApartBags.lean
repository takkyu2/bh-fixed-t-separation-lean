module

public import Sweep.TagComparison

/-! # Exact splitting of connected compatible families in two separated regions -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott.Catalogue
set_option synthInstance.maxSize 512

variable {V Ω : Type} [DecidableEq V] [DecidableEq Ω] [Fintype Ω]
  (F : Catalogue V Ω) {w w' : Ω → ℝ} {Q : Ω → ℤ}
  {D E T S : Finset V} {A : Finset Ω} {p : Ω} {x : V}

variable {B : Finset Ω} (h : Disjoint (F.graph.near D) E)
include h

omit [DecidableEq Ω] [Fintype Ω] in
theorem apart_sets : Disjoint D E := h.mono_left (F.graph.subset_near _)

omit [DecidableEq Ω] in
theorem apart_objects : Disjoint (F.objects D) (F.objects E) := by
  refine disjoint_left.mpr fun p hp hq => ?_
  obtain ⟨hd,⟨x,hx⟩,_⟩ := F.mem_objects.mp hp
  exact disjoint_left.mp (F.apart_sets h) (hd hx) ((F.mem_objects.mp hq).1 hx)

omit [DecidableEq Ω] in
theorem classify (hp : p ∈ F.objects (D ∪ E)) : p ∈ F.objects D ∨ p ∈ F.objects E := by
  obtain ⟨hs,hc⟩ := F.mem_objects.mp hp
  by_cases he : ∃ x ∈ F.supp p, x ∈ D
  · obtain ⟨x,hx,hd⟩ := he
    refine Or.inl (F.mem_objects.mpr ⟨hc.2 x hx D ?_ ?_,hc⟩)
    · exact fun a ha b hb hh => (mem_union.mp (hs hb)).resolve_right fun hb' =>
        disjoint_left.mp h (F.graph.mem_near.mpr ⟨a,ha,hh⟩) hb'
    intro y _ hy
    rwa [mem_singleton.mp hy]
  exact Or.inr (F.mem_objects.mpr ⟨fun x hx => (mem_union.mp (hs hx)).resolve_left
    fun h' => he ⟨x,hx,h'⟩,hc⟩)

theorem apart_union (ha : A ∈ F.bags D) (hb : B ∈ F.bags E) :
    A ∪ B ∈ F.bags (D ∪ E) := by
  obtain ⟨hs,he⟩ := F.mem_bags.mp ha
  obtain ⟨ht,hf⟩ := F.mem_bags.mp hb
  have cross (p) (hp : p ∈ A) (q) (hq : q ∈ B) : Disjoint (F.ban p) (F.supp q) :=
    h.mono (F.graph.near_mono (F.mem_objects.mp (hs hp)).1) (F.mem_objects.mp (ht hq)).1
  refine F.mem_bags.mpr ⟨union_subset (hs.trans (F.objects_mono subset_union_left))
    (ht.trans (F.objects_mono subset_union_right)),?_⟩
  intro p hp q hq hn
  rcases mem_union.mp hp with hp|hp <;> rcases mem_union.mp hq with hq|hq
  · exact he p hp q hq hn
  · exact cross p hp q hq
  · exact F.ban_symm (cross q hq p hp)
  exact hf p hp q hq hn

theorem apart_recover (ha : A ∈ F.bags D) (hb : B ∈ F.bags E) :
    (A ∪ B) ∩ F.objects D = A ∧ (A ∪ B) ∩ F.objects E = B := by
  have hd := F.apart_objects h
  have hs := (F.mem_bags.mp ha).1
  have ht := (F.mem_bags.mp hb).1
  constructor
  · ext p
    rw [mem_inter,mem_union]
    exact ⟨fun he => he.1.resolve_right fun hb' => disjoint_left.mp hd he.2 (ht hb'),
      fun h => ⟨Or.inl h,hs h⟩⟩
  ext p
  rw [mem_inter,mem_union]
  exact ⟨fun he => he.1.resolve_left fun ha' => disjoint_left.mp hd (hs ha') he.2,
    fun h => ⟨Or.inr h,ht h⟩⟩

end Mott.Catalogue

