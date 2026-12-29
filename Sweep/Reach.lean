module

public import Mathlib

/-! # Reachability in the spatial projection of a finite family of polymers -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Sweep.Cluster
set_option synthInstance.maxSize 512

variable {S Ω : Type} [DecidableEq S] [DecidableEq Ω]
  {X : Ω → Finset S} {A B D : Finset Ω} {R T : Finset S} {z : Ω} {x : S}


/-- A spatial set is closed if a polymer touching the set lies wholly inside. -/
def Closed (X : Ω → Finset S) (A : Finset Ω) (R : Finset S) : Prop :=
  ∀ z ∈ A, ∀ x ∈ R, x ∈ X z → X z ⊆ R

/-- Every member of A can be reached from a root in R. -/
def Attached (X : Ω → Finset S) (R : Finset S) (A : Finset Ω) : Prop :=
  ∀ T, R ⊆ T → Closed X A T → ∀ z ∈ A, ∃ x ∈ T, x ∈ X z

omit [DecidableEq Ω] [DecidableEq S] in
theorem attached_empty (X : Ω → Finset S) (R : Finset S) : Attached X R ∅ := by
  simp [Attached]

theorem attached_peel (h : Attached X R (insert z B)) : Attached X (R ∪ X z) B := by
  intro T hT hc v hv
  obtain ⟨h₁,h₂⟩ := union_subset_iff.mp hT
  refine h T h₁ ?_ v (mem_insert_of_mem hv)
  intro p hp a ha he
  rcases mem_insert.mp hp with rfl | hit
  · exact h₂
  exact hc p hit a ha he

omit [DecidableEq Ω] [DecidableEq S] in
theorem attached_hit (h : Attached X R A) (ha : A.Nonempty) :
    ∃ z ∈ A, ∃ x ∈ R, x ∈ X z := by
  by_contra hh
  have hc : Closed X A R := fun z hz x hx ht => False.elim (hh ⟨z,hz,x,hx,ht⟩)
  obtain ⟨p,hp⟩ := ha
  exact hh ⟨p,hp,h R (Subset.refl _) hc _ hp⟩

variable [Fintype S]

def region (X : Ω → Finset S) (A : Finset Ω) (x : S) : Finset S :=
  univ.filter fun y => ∀ T, x ∈ T → Closed X A T → y ∈ T

def component (X : Ω → Finset S) (A : Finset Ω) (x : S) : Finset Ω :=
  A.filter fun z => ∃ y ∈ region X A x, y ∈ X z

omit [DecidableEq Ω] in
theorem mem_region : x ∈ region X A x := mem_filter.mpr ⟨mem_univ _,fun _ h _ => h⟩

omit [DecidableEq Ω] in
theorem region_le (hx : x ∈ T) (hc : Closed X A T) : region X A x ⊆ T :=
  fun _ h => (mem_filter.mp h).2 _ hx hc

omit [DecidableEq Ω] in
theorem closed_region : Closed X A (region X A x) := by
  intro z hz a ha he b hb
  exact mem_filter.mpr ⟨mem_univ _,fun T hx hT =>
    hT _ hz _ (region_le hx hT ha) he hb⟩

omit [DecidableEq Ω] in
theorem component_sub : component X A x ⊆ A := filter_subset _ _

omit [DecidableEq Ω] in
theorem sub_region (h : z ∈ component X A x) : X z ⊆ region X A x := by
  obtain ⟨hz,y,hy,hu⟩ := mem_filter.mp h
  exact closed_region z hz y hy hu

omit [DecidableEq Ω] in
theorem component_attached (X : Ω → Finset S) (x : S) (A : Finset Ω) :
    Attached X {x} (component X A x) := by
  intro T hx hc z hz
  have h : Closed X A (region X A x ∩ T) := by
    intro p hp a ha he b hb
    obtain ⟨h₁,h₂⟩ := mem_inter.mp ha
    exact mem_inter.mpr ⟨closed_region _ hp _ h₁ he hb,
      hc p (mem_filter.mpr ⟨hp,a,h₁,he⟩) a h₂ he hb⟩
  have hs : region X A x ⊆ region X A x ∩ T := region_le
    (mem_inter.mpr ⟨mem_region, singleton_subset_iff.mp hx⟩) h
  obtain ⟨_,y,hy,hu⟩ := mem_filter.mp hz
  exact ⟨y, (mem_inter.mp (hs hy)).2,hu⟩

omit [DecidableEq Ω] in
theorem region_card (X : Ω → Finset S) (x : S) (A : Finset Ω) :
    (region X A x).card ≤ 1 + ∑ z ∈ component X A x, (X z).card := by
  let B := (component X A x).biUnion X
  have h : Closed X A ({x} ∪ B) := by
    intro p hp a ha he b hb
    have hh : a ∈ region X A x := by
      rcases mem_union.mp ha with h | h
      · rw [mem_singleton.mp h]; exact mem_region
      obtain ⟨z,hz,ha⟩ := mem_biUnion.mp h
      exact sub_region hz ha
    exact mem_union_right _ (mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨hp,a,hh,he⟩,hb⟩)
  have hs : region X A x ⊆ {x} ∪ B := region_le (mem_union_left _ (mem_singleton_self x)) h
  exact (card_le_card hs).trans ((card_union_le _ _).trans
    (Nat.add_le_add (card_singleton x).le card_biUnion_le))

end Sweep.Cluster
