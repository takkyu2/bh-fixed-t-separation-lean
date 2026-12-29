module

public import Sweep.BraidMesh

/-! # Testing a single cycle by inserting one distinguished pin -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Wind.Resolvent
set_option synthInstance.maxSize 512

variable {α : Type} [Fintype α] {f g : Perm α} {x y z a b : α}
  {T P U : Finset α}
open Mott.Marks


def linked (f : Perm α) (T : Finset α) :=
  ∀ x ∈ T, ∀ y ∈ T, f.SameCycle x y

omit [Fintype α] in
theorem linked_mono (h : linked f T) (hp : P ⊆ T) : linked f P :=
  fun x hx y hy => h x (hp hx) y (hp hy)

omit [Fintype α] in
theorem linked_insert (hx : x ∈ T) :
    linked f (insert z T) ↔ linked f T ∧ f.SameCycle x z := by
  refine ⟨fun h => ⟨linked_mono h (subset_insert _ _),
    h x (mem_insert_of_mem hx) z (mem_insert_self _ _)⟩,?_⟩
  rintro ⟨h,hz⟩
  have h₁ : ∀ i ∈ insert z T, f.SameCycle x i := by
    intro i hi
    rcases mem_insert.mp hi with rfl|hi
    · exact hz
    exact h _ hx _ hi
  exact fun i hi j hj => (h₁ _ hi).symm.trans (h₁ _ hj)

omit [Fintype α] in
theorem linked_insert_live (ht : T.Nonempty) :
    linked f (insert z T) ↔ linked f T ∧ Live f T z := by
  obtain ⟨x,hx⟩ := ht
  rw [linked_insert hx]
  refine ⟨fun h => ⟨h.1,x,hx,h.2⟩,?_⟩
  rintro ⟨h,y,hy,hz⟩
  exact ⟨h,(h x hx y hy).trans hz⟩

theorem linked_transport (he : nextPin f T = nextPin g T)
    (hx : x ∈ T) (hy : y ∈ T) (h : f.SameCycle x y) : g.SameCycle x y := by
  have hi : ∃ i, g.SameCycle x i ∧ Arc f T i y := by
    refine follow (A := fun w => ∃ i, g.SameCycle x i ∧ Arc f T i w)
      ⟨x,.rfl,.start hx⟩ h ?_
    rintro w ⟨i,hc,hw⟩
    by_cases hh : f w ∈ T
    · have hm : Arrival f T i (f w) := ⟨hh,by simpa using hw⟩
      have e := (next_arrival _ hw.mem).unique hm
      rw [he] at e
      refine ⟨_,hc.trans ?_,.start hh⟩
      rw [← e]
      exact next_same _ _ _
    exact ⟨_,hc,hw.pass hh⟩
  obtain ⟨i,hc,hw⟩ := hi
  exact hw.stop hy ▸ hc

theorem linked_iff (e : nextPin f T = nextPin g T) :
    linked f T ↔ linked g T :=
  ⟨fun h _ hi _ hj => linked_transport e hi hj (h _ hi _ hj),
   fun h _ hi _ hj => linked_transport e.symm hi hj (h _ hi _ hj)⟩

omit [Fintype α] in
theorem pin_thin (ha : Arc f P x a) (ht : T ⊆ P) (hx : x ∈ T) : Arc f T x a := by
  induction ha with
  | start => exact .start hx
  | pass _ h ih => exact ih.pass (fun hg => h (ht hg))

theorem lone_pin (f : Perm α) (hz : z ∉ T) :
    ¬Live f T z ↔ nextPin f (insert z T) z = z := by
  have hd : Disjoint ({z} : Finset α) T := by simp [hz]
  simpa [singleton_union] using (avoids_iff (f := f) hd)

theorem lone_equiv (he : FlipAt f g a b) (hb : Arc f P z b)
    (hi : ¬Live f T z) : linked f T ↔ linked g T := by
  have hu : ∀ i ∈ users f T a b, Arc f T i a := by
    intro i h
    exact (mem_users.mp h).resolve_right (fun h' =>
      hi ⟨i,h'.mem,h'.same.trans hb.same.symm⟩)
  exact linked_iff (he.next_eq (card_le_one.mpr fun i h j h' =>
    (hu i h).unique (hu j h')))

def attached (f : Perm α) (T : Finset α) (z x : α) :=
  linked f (insert z T) ∧ nextPin f (insert z T) x = z

def detached (f : Perm α) (T : Finset α) (z : α) :=
  linked f T ∧ ¬Live f T z

theorem attach_flip (he : FlipAt f g a b) (ha : Arc f P x a) (hb : Arc f P z b)
    (ht : T ⊆ P) (hx : x ∈ T) (hz : z ∉ T) :
    attached g T z x ↔ detached f T z := by
  have hn : x ≠ z := ne_of_mem_of_not_mem hx hz
  have hs := insert_subset hb.mem ht
  rw [attached,detached,rerouted he (pin_thin ha hs (mem_insert_of_mem hx))
    (pin_thin hb hs (mem_insert_self _ _)) hn,← lone_pin f hz,linked_insert hx]
  have hg (hi : ¬ Live f T z) : g.SameCycle x z := by
    have h := next_same g (insert z T) x
    rw [rerouted he (pin_thin ha hs (mem_insert_of_mem hx))
      (pin_thin hb hs (mem_insert_self _ _)) hn,(lone_pin f hz).mp hi] at h
    exact h
  constructor
  · exact fun h => ⟨(lone_equiv he hb h.2).mpr h.1.1,h.2⟩
  exact fun h => ⟨⟨(lone_equiv he hb h.2).mp h.1,hg h.2⟩,h.2⟩

end Mott.Wind.Resolvent
