module

public import Sweep.PriorSite

/-! # Localized clock observations on a physical prefix -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott
set_option synthInstance.maxSize 512

variable {E U Ω : Type} {n m k L : ℕ}

variable {τ : Type} {p d K : ℕ} [NeZero K]

variable {T J R b k₀ j a N M : ℕ} {θ : ℝ} [NeZero L] [NeZero T]

def Calendar.part (D : Calendar τ m d) (X : Finset (Site L)) (z : Film (Site L) K n m) :=
  ∃ y ∈ X, ∃ l, D.inside l ∧ (l,y) ∈ support z

def Calendar.prefixPass [Fintype τ] (D : Calendar τ m d) (hk : 2 ≤ K) (hL : 3 ≤ L)
    (X : Finset (Site L)) (test : Calendar.Clock τ X → Prop)
    (A : Finset (Film (Site L) K n m)) :=
  (D.grid hk hL n X).accepts test (A.filter (D.part X))

omit [NeZero L] in
theorem Calendar.bell_part (D : Calendar τ m d) (hk : 2 ≤ K) (hL : 3 ≤ L)
    {X : Finset (Site L)} {t : τ} {e : ↥(touches X)} {u : Detail n d} :
    D.part X ((D.grid hk hL n X).build t e u) := by
  have hl := layer_le_of_serial (bell_later e.val (D.room t) u).le
  have hh : D.layer t ∈ Icc (D.layer t) (bell e.val (D.layer t) u).b.1 :=
    mem_Icc.mpr ⟨le_rfl,hl⟩
  have hs : support ((D.grid hk hL n X).build t e u) = _ :=
    ring_support hk hL e.val (D.room t) u
  rcases mem_touches.mp e.property with he|he
  · exact ⟨src e.val,he,D.layer t,.inr ⟨t,le_rfl⟩,hs.symm ▸
      mem_product.mpr ⟨hh,mem_insert_self _ _⟩⟩
  exact ⟨dst e.val,he,D.layer t,.inr ⟨t,le_rfl⟩,hs.symm ▸
    mem_product.mpr ⟨hh,mem_insert_of_mem (mem_singleton_self _)⟩⟩

namespace Book
variable (B : Book τ L K n m p d) {F : Frame T L} {x : τ → Chime T}


def PriorShows (B : Book τ L K n m p d) (F : Frame T L) (x : τ → Chime T) :=
  (∀ z ∈ F.window, B.PriorSite z) ∧
  ∀ t (e : ↥(touches F.window)), x t = some (F.lens e) ↔
    ∃ i, B.trial i = t ∧ B.edge i = e.val

variable [Fintype τ]

theorem prior_display (G : Programme τ J R b k₀ j)
    (h : B.cal.prefixPass B.two B.large F.window (G.passes F.lens k a θ) B.bag) :
    ∃ x, G.Test k a θ x ∧ B.PriorShows F x := by
  obtain ⟨z,hz,x,hx,hc⟩ := h
  let D := B.cal.grid B.two B.large n F.window
  refine ⟨x,hx,?_,?_⟩
  · intro y hy l hi' hl
    rw [← cover_pieces B.routed] at hl
    obtain ⟨u,hu,hl⟩ := mem_biUnion.mp hl
    have hv : u ∈ B.bag.filter (B.cal.part F.window) :=
      mem_filter.mpr ⟨hu,y,hy,l,hi',hl⟩
    rw [← hz] at hv
    obtain ⟨t,e,v,_,rfl⟩ := D.mem_draw.mp hv
    let i : B.Mark := ⟨(t,e.val,v),hu⟩
    exact ⟨i,(B.covers_iff i).mpr hl⟩
  intro t e
  rw [← select_some,hc,MarkGrid.forget]
  constructor
  · intro he
    obtain ⟨⟨f,u⟩,h₁,h₂⟩ := Option.map_eq_some_iff.mp he
    change f = e at h₂
    subst f
    have hv := D.installed.mpr h₁
    change _ ∈ (B.cal.grid B.two B.large n F.window).draw z at hv
    rw [hz,mem_filter] at hv
    exact ⟨⟨(t,e.val,u),hv.1⟩,rfl,rfl⟩
  rintro ⟨⟨⟨s,f,u⟩,hi⟩,h₁,h₂⟩
  change s = t at h₁
  change f = e.val at h₂
  subst s f
  have hv : D.build t e u ∈ B.bag.filter (B.cal.part F.window) :=
    mem_filter.mpr ⟨hi,B.cal.bell_part B.two B.large⟩
  rw [← hz] at hv
  rw [D.installed.mp hv]; rfl

omit [Fintype τ] in
theorem prior_watches_unique (H : B.PriorShows F x) {i i' : B.Mark}
    (hi : B.watches F i) (hi' : B.watches F i') (he : B.trial i = B.trial i') : i = i' := by
  have h₁ := (H.2 (B.trial i') ⟨_,hi⟩).mpr ⟨i,he,rfl⟩
  have h₂ := (H.2 (B.trial i') ⟨_,hi'⟩).mpr ⟨i',rfl,rfl⟩
  have hu : B.edge i = B.edge i' :=
    congrArg Subtype.val (F.lens.injective (Option.some.inj (h₁.symm.trans h₂)))
  have hh := B.at_trial i
  rw [he,hu] at hh
  exact B.exclusive hh (B.at_trial i')

end Book
end Mott

