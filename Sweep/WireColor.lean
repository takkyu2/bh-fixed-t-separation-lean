module

public import Sweep.WireRelay

/-! # Transport of local invariants along the matched labels -/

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

namespace SectionMap
variable {s : α → ℝ} (h : SectionMap D Z σ u) (e : SectionMap E W σ v)

def solid (D : Switches ι α) (u : Toss ι → α → Fin p) (P : Finset α) (c : Toss ι)
    (s : α → ℝ) (a : Fin p) := ∀ x, u c x = a → DyeAt D P c s x

include h

omit [Fintype α] in
theorem shade (ha : solid D u P c s a) (hl : Live (D.run c) P (Z a))
    (hx : Arc (D.run c) (levelSet Z) (Z a) x) : s x = s (Z a) := by
  induction hx with
  | start => rfl
  | @pass x hx _ ih =>
    have ht : u c x = a := Z.injective ((h.trail c x).unique hx)
    obtain ⟨r,hr,he⟩ := hl
    exact (ha x ht ⟨r,hr,he.trans hx.same⟩).1.trans ih

omit [Fintype α] in
theorem forward (ha : solid D u P c s a) (hl : Live (D.run c) P (Z a)) :
    s (Z (σ c a)) = s (Z a) := by
  have ht := (h.cross c a).2
  have hh := h.shade ha hl ht
  have hu := Z.injective ((h.trail c _).unique ht)
  obtain ⟨r,hr,he⟩ := hl
  have hw := (ha _ hu ⟨r,hr,he.trans ht.same⟩).1
  rw [apply_symm_apply] at hw
  exact hw.trans hh

omit [Fintype α] in
theorem joined (hi : InputOf D i x) (hj : InputOf D i y)
    (hx : solid D u P c s (u c x)) (hy : solid D u P c s (u c y))
    (hl : Live (D.run c) P (Z (u c x))) (hr : Live (D.run c) P (Z (u c y))) :
    s (Z (u c y)) = s (Z (u c x)) := by
  rw [← h.shade hx hl (h.trail c x),← h.shade hy hr (h.trail c y)]
  obtain ⟨a,ha,he⟩ := hl
  obtain ⟨b,hb,hf⟩ := hr
  exact (hx x rfl ⟨a,ha,he.trans (h.trail c x).same⟩).2.2 i y hi hj
    ⟨b,hb,hf.trans (h.trail c y).same⟩

include e

theorem matching (hn : u c (D.left i) ≠ u c (D.right i)) (hi : InputOf E i z) :
    ∃ x, InputOf D i x ∧ u c x = v c z := by
  rcases h.arms e hn with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;> rcases hi with rfl|rfl
  · exact ⟨_,.inl rfl,h₁.symm⟩
  · exact ⟨_,.inr rfl,h₂.symm⟩
  · exact ⟨_,.inr rfl,h₁.symm⟩
  exact ⟨_,.inl rfl,h₂.symm⟩

theorem painted (hn : ∀ i, u c (D.left i) ≠ u c (D.right i))
    (hx : solid D u P c s (v c z)) (hy : solid D u P c s (v c ((E.run c).symm z)))
    (hg : ∀ i w, InputOf E i z → InputOf E i w → solid D u P c s (v c w)) :
    DyeAt E (relay Z v c (mesh (D.run c) P)) c (fun w => s (Z (v c w))) z := by
  intro hz
  have hm (w) : Live (E.run c) (relay Z v c (mesh (D.run c) P)) w ↔
      Live (D.run c) P (Z (v c w)) := (h.live e rfl w).trans mem_mesh
  have hl := (hm _).mp hz
  dsimp only
  refine ⟨?_,?_,?_⟩
  · rcases e.advance c z with h'|h' <;> rw [h']
    exact h.forward hx hl
  · have hh := e.advance c ((E.run c).symm z)
    rw [apply_symm_apply] at hh
    rcases hh with hh|hh
    · rw [hh]
    rw [hh]
    exact (h.forward hy ((hm _).mp ((live_step _ _ _).mp (by
      rw [apply_symm_apply]; exact hz)))).symm
  intro i w hi hj hw
  obtain ⟨x,hx',he⟩ := h.matching e (hn i) hi
  obtain ⟨y,hy',hf⟩ := h.matching e (hn i) hj
  have hh := h.joined (P := P) (c := c) (s := s) hx' hy'
  rw [he,hf] at hh
  exact hh hx (hg i w hi hj) hl ((hm _).mp hw)

end SectionMap

end Mott.Wind.Resolvent
