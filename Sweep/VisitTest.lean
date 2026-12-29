module

public import Sweep.VisitArc

/-! # A local change with specified values on pairs of different stopped prefixes -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Marks
set_option synthInstance.maxSize 512

variable {p n k l r : ℕ} {f g : Wiring p} {P : Finset (Fin p)}
  {x y a b z : Fin p} {i j h : Fin r} {X : Fin r → Fin p} {τ : Wiring r}


structure Test (P : Finset (Fin p)) (x y : Fin p) (N G : Wiring p → ℝ) : Prop where
  first : x ∈ P
  second : y ∈ P
  ne : x ≠ y
  unit : ∀ f, N f ∈ Set.Icc 0 1
  bound : ∀ f, |G f| ≤ 1
  turn : ∀ {f g : Wiring p} {a b}, FlipAt f g a b → Arc f P x a → Arc f P y b →
    N g - N f = G f

theorem same_cross (he : FlipAt f g a b) (ha : Arc f P x a) (hb : Arc f P y b)
    (hne : x ≠ y) : g.SameCycle x y ↔ ¬ f.SameCycle x y := by
  have ht : a ≠ b := fun e => hne ((e ▸ ha : Arc f P x b).unique hb)
  have hu := (he.arc_fixed ha hb hne).same
  have hv := (he.swap.arc_fixed hb ha hne.symm).same
  rcases he.cases ht with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · exact iff_of_true (hu.trans (h₂.trans hv.symm))
      (fun hh => h₁ (ha.same.symm.trans (hh.trans hb.same)))
  exact iff_of_false (fun hh => h₂ (hu.symm.trans (hh.trans hv)))
    (not_not.mpr (ha.same.trans (h₁.trans hb.same.symm)))

def splitScore (x y : Fin p) (f : Wiring p) := 1 - 2 * flag (f.SameCycle x y)

theorem split_test (hx : x ∈ P) (hy : y ∈ P) (hne : x ≠ y) :
    Test P x y (fun f => flag (f.SameCycle x y)) (splitScore x y) := by
  refine ⟨hx,hy,hne,fun _ => flag_unit _,?_,?_⟩
  · intro f; unfold splitScore flag; split <;> norm_num
  intro f g a b he ha hb
  rw [same_cross he ha hb hne]
  by_cases ht : f.SameCycle x y <;> norm_num [splitScore,flag,ht]

theorem side_reach (he : FlipAt f g a b) (ha : Arc f P x a) (hb : Arc f P y b)
    (hz : z ∈ P) (hx : z ≠ x) (hy : z ≠ y) (h : Reach f P z k) : Reach g P z k := by
  intro l hl hk
  have ho : Off f g (fun u => u = a ∨ u = b) :=
    fun u hu => he.other u (fun e => hu (.inl e)) (fun e => hu (.inr e))
  have hh (j) (hj : j < l) : ¬((f^j) z = a ∨ (f^j) z = b) := by
    have hu := (h.shorter (hj.le.trans hk)).arc hz
    rintro (h|h)
    · exact hx ((h ▸ hu : Arc f P z a).unique ha)
    exact hy ((h ▸ hu : Arc f P z b).unique hb)
  rw [same_until ho z hh]
  exact h l hl hk

theorem side_iff (he : FlipAt f g a b) (ha : Arc f P x a) (hb : Arc f P y b)
    (hne : x ≠ y) (hz : z ∈ P) (hx : z ≠ x) (hy : z ≠ y) :
    Reach g P z k ↔ Reach f P z k :=
  ⟨side_reach he.symm (he.arc_fixed ha hb hne) (he.swap.arc_fixed hb ha hne.symm) hz hx hy,
    side_reach he ha hb hz hx hy⟩

end Mott.Marks
