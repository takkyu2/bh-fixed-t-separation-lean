module

public import Sweep.WeekPortion

/-! # Local tests on a specific interval identify precisely the actual exchanges -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott
set_option synthInstance.maxSize 512


variable {τ : Type} {L K p n m k l₀ d N M : ℕ}


open Chime BoxGrid Atlas
variable [NeZero K] [NeZero L] {T H R b₀ k₀ j a C S J : ℕ} {θ ε : ℝ}

namespace Book
variable (B : Book (Fin (k+1) × τ) L K n m p d)
  (h : Weeks k l₀ m) {b f : Fin (k+1)} {i : B.Mark} {π : Reel p n m}
  (α : Stamp N M ≃ τ)

variable [NeZero T] {F : Frame T L} {x : τ → Chime T} {q : ℕ}

def BlockShows (b : Fin (k+1)) (F : Frame T L) (x : τ → Chime T) :=
  (∀ z ∈ F.window, B.BlockSite h b z) ∧
  ∀ t (e : ↥(touches F.window)), x t = some (F.lens e) ↔
    ∃ i, B.trial i = (b,t) ∧ B.edge i = e.val

variable [Fintype τ]

theorem block_display {U : Calendar τ l₀ d} (hcal : B.cal = h.book U)
    (G : Programme τ J R b₀ k₀ j)
    (hp : h.pass B.cal b B.two B.large F.window (G.passes F.lens q a θ) B.bag) :
    ∃ x, G.Test q a θ x ∧ B.BlockShows h b F x := by
  obtain ⟨z,hz,x,hx,hc⟩ := hp
  let D := (Weeks.portion B.cal b).grid B.two B.large n F.window
  refine ⟨x,hx,?_,?_⟩
  · intro y hy l hi' hl
    rw [← cover_pieces B.routed] at hl
    obtain ⟨u,hu,hl⟩ := mem_biUnion.mp hl
    have hv : u ∈ B.bag.filter (h.part b F.window) :=
      mem_filter.mpr ⟨hu,y,hy,l,hi',hl⟩
    rw [← hz] at hv
    obtain ⟨t,e,v,_,rfl⟩ := D.mem_draw.mp hv
    let i : B.Mark := ⟨((b,t),e.val,v),hu⟩
    exact ⟨i,(B.covers_iff i).mpr hl⟩
  intro t e
  rw [← select_some,hc,MarkGrid.forget]
  constructor
  · intro he
    obtain ⟨⟨f,u⟩,h₁,h₂⟩ := Option.map_eq_some_iff.mp he
    change f = e at h₂
    subst f
    have hv := D.installed.mpr h₁
    change _ ∈ ((Weeks.portion B.cal b).grid B.two B.large n F.window).draw z at hv
    rw [hz,mem_filter] at hv
    exact ⟨⟨((b,t),e.val,u),hv.1⟩,rfl,rfl⟩
  rintro ⟨⟨⟨s,f,u⟩,hi⟩,h₁,h₂⟩
  change s = (b,t) at h₁
  change f = e.val at h₂
  subst s f
  have hv : D.build t e u ∈ B.bag.filter (h.part b F.window) :=
    mem_filter.mpr ⟨hi,h.bell_part B.cal U b hcal B.two B.large⟩
  rw [← hz] at hv
  rw [D.installed.mp hv]; rfl


omit [Fintype τ] in
theorem block_watches_unique (H : B.BlockShows h b F x) {i i' : B.Mark}
    (hi : B.watches F i) (hi' : B.watches F i') {t}
    (he : B.trial i = (b,t)) (he' : B.trial i' = (b,t)) : i = i' := by
  have h₁ := (H.2 _ ⟨_,hi⟩).mpr ⟨i,he,rfl⟩
  have h₂ := (H.2 _ ⟨_,hi'⟩).mpr ⟨i',he',rfl⟩
  have hu : B.edge i = B.edge i' :=
    congrArg Subtype.val (F.lens.injective (Option.some.inj (h₁.symm.trans h₂)))
  have hh := B.at_trial i
  rw [he.trans he'.symm,hu] at hh
  exact B.exclusive hh (B.at_trial i')

end Book
end Mott
