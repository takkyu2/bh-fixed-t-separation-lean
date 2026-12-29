module

public import Winding.Marked

/-! # Support of the loops retained by a family of marked ports -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Wind.Resolvent
set_option synthInstance.maxSize 512

variable {α : Type} [Fintype α] {f g : Perm α} {x y z a b : α}
  {B P C : Finset α} {q d : α → ℝ}


def mesh (f : Perm α) (P : Finset α) : Finset α := univ.filter (Live f P)

@[simp] theorem mem_mesh : x ∈ mesh f P ↔ Live f P x := by simp [mesh]

theorem marked (f : Perm α) (P : Finset α) : P ⊆ mesh f P :=
  fun x hx => mem_mesh.mpr ⟨x,hx,.rfl⟩

theorem closed (hc : mesh f P = B) (x : α) : f x ∈ B ↔ x ∈ B := by
  subst B; rw [mem_mesh,mem_mesh,live_step]

theorem rotate (hc : mesh f P = B) (r : α → ℝ) : ∑ z ∈ B, r (f z) = ∑ z ∈ B, r z := by
  rw [← sum_image f.injective.injOn]
  have h : B.image f = B := by
    ext z
    obtain ⟨x,rfl⟩ := f.surjective z
    simp [mem_image, f.injective.eq_iff,closed hc]
  rw [h]

theorem covers (hx : x ∈ mesh f P) (h : f.SameCycle x y) : y ∈ mesh f P := by
  obtain ⟨p,hp,he⟩ := mem_mesh.mp hx
  exact mem_mesh.mpr ⟨p,hp,he.trans h⟩

theorem add_one (f : Perm α) (P : Finset α) (x : α) :
    mesh f (insert x P) = mesh f P ∪ loop f x := by
  ext z
  rw [mem_union,mem_mesh,mem_mesh,mem_loop]
  constructor
  · rintro ⟨y,hy,h⟩
    rcases mem_insert.mp hy with rfl | he
    · exact .inr h
    exact .inl ⟨y,he,h⟩
  rintro (⟨p,hp,h⟩|h)
  · exact ⟨p,mem_insert_of_mem hp,h⟩
  exact ⟨x,mem_insert_self _ _,h⟩

theorem add_live (hx : x ∈ mesh f P) : mesh f (insert x P) = mesh f P := by
  rw [add_one,union_eq_left.mpr]
  exact fun _ hz => covers hx (mem_loop.mp hz)

theorem apart (hx : x ∉ mesh f P) : Disjoint (mesh f P) (loop f x) := by
  exact disjoint_left.mpr fun _ hz ht => hx (covers hz (mem_loop.mp ht).symm)

theorem gap (h : mesh f (insert x P) = B) (hn : mesh f P ≠ B) :
    B \ mesh f P = loop f x := by
  have hx : x ∉ mesh f P := fun hx => hn ((add_live hx).symm.trans h)
  rw [← h,add_one]
  ext z
  rw [Finset.mem_sdiff,mem_union]
  exact ⟨fun h => h.1.resolve_left h.2,fun hz =>
    ⟨.inr hz, fun h => disjoint_left.mp (apart hx) h hz⟩⟩

def One (f : Perm α) (B P : Finset α) : Prop :=
  mesh f P ≠ B ∧ ∃ x, mesh f (insert x P) = B

theorem one_iff : One f B P ↔ ∃ C ∈ loops f, Disjoint C P ∧ mesh f P ∪ C = B := by
  constructor
  · rintro ⟨hn,x,hx⟩
    have ha : x ∉ mesh f P := fun h => hn ((add_live h).symm.trans hx)
    exact ⟨_,listed f x,Disjoint.mono_right (marked _ _) (apart ha).symm,
      (add_one _ _ _).symm.trans hx⟩
  rintro ⟨C,hC,hd,h⟩
  obtain ⟨x,_,rfl⟩ := mem_image.mp hC
  have hn : x ∉ mesh f P := by
    intro ht
    obtain ⟨p,hp,he⟩ := mem_mesh.mp ht
    exact disjoint_left.mp hd (mem_loop.mpr he.symm) hp
  exact ⟨fun hh => hn (hh.symm ▸ (h ▸ mem_union_right _ (own _ _))),
    x,(add_one _ _ _).trans h⟩

theorem one_insert (h : One f B P) : mesh f (insert x P) = B ↔ x ∈ B \ mesh f P := by
  obtain ⟨hn,y,hy⟩ := h
  constructor
  · intro hx; rw [gap hx hn]; exact own _ _
  rw [gap hy hn,mem_loop]
  intro hx
  rw [add_one,← loop_eq hx,← add_one,hy]

end Mott.Wind.Resolvent
