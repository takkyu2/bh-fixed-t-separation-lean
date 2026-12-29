module

public import Sweep.SpanResult

/-! # Communication among nearest states of the surviving Markov chain -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Spatial
set_option synthInstance.maxSize 512

open Wind Wind.Resolvent Sweep.Chain Patch
variable {X : Type} [Fintype X] {K : Matrix X X ℝ} {x y : X}
  {L j u t : ℕ} [NeZero L] {s : X → Site L} {o v : Site L}
  {r : Site L → ℕ} {f : X → ℝ} {F : Site L → ℝ}


def localChain (K : Matrix X X ℝ) (s : X → Site L) (o : Site L) (u : ℕ) :=
  1 ≤ u ∧ width (u+1) ≤ L ∧ #(vicinityAt s o (u+1)) ≤ spanSize u ∧
    ∃ j ≤ u, (∃ x, separation o (s x) ≤ j) ∧
      ∀ x y, separation o (s x) ≤ j+1 → separation o (s y) ≤ j+1 →
        Sweep.Chain.Connected K 2 (vicinityAt s o (u+1)) x y

def routes (K : Matrix X X ℝ) (s : X → Site L) (r : Site L → ℕ) :=
  ∀ o, localChain K s o (r o)

def nearest (s : X → Site L) (o : Site L) (x : X) :=
  ∀ y, separation o (s x) ≤ separation o (s y)

def readings (s : X → Site L) (f : X → ℝ) (F : Site L → ℝ) :=
  ∀ (o : Site L) (c d : ℝ), (∀ x, nearest s o x → (f x-c)^2 ≤ d) → (F o-c)^2 ≤ d

variable {ι : Type} [DecidableEq ι] {D : Switches ι X} {c : Toss ι} {A B : Finset X}
  {q : Axis → X → ℝ}

omit [NeZero L] in
theorem spanned.chain (h : spanned D A (distAt s o) u) (hu : 1 ≤ u)
    (hw : width (u+1) ≤ L) (hb : D.Built) (hc : Resolvent.mesh (D.run c) B = A)
    (he : Embedded D s q) : localChain (live D A c) (Resolvent.place s A) o u := by
  obtain ⟨hh,j,hj,z,hz,hp,hf⟩ := h
  have hi : Resolvent.Isolated D A A c :=
    ⟨Subset.rfl,Resolvent.closed hc,fun _ h₁ h₂ => iff_of_true h₁ h₂⟩
  refine ⟨hu,hw,le_trans ?_ hh,j,hj,⟨⟨z,hz⟩,hp⟩,?_⟩
  · exact card_le_card_of_injOn Subtype.val (fun x hx => mem_filter.mpr
      ⟨mem_univ _,(mem_vicinityAt (s:=Resolvent.place s A) (o:=o) (R:=u+1) (x:=x)).mp hx⟩) Subtype.val_injective.injOn
  intro x y hx hy
  refine agree_path hb hc he le_rfl hi x y ?_
  intro f h
  exact (hf _ y.property hy f h).symm.trans (hf _ x.property hx f h)

theorem routes.sample (h : routes K s r) (f : X → ℝ) : ∃ F, readings s f F := by
  obtain ⟨_,_,⟨x,_⟩,_⟩ := (h 0).2.2.2
  have he (o : Site L) : ∃ x, nearest s o x := by
    obtain ⟨a,_,ha⟩ := exists_min_image univ (fun y => separation o (s y)) ⟨x,mem_univ _⟩
    exact ⟨a,fun y => ha y (mem_univ _)⟩
  choose a ha using he
  exact ⟨f ∘ a, fun o _ _ hh => hh _ (ha o)⟩

end Mott.Spatial
