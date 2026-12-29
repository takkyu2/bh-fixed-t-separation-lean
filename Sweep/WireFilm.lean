module

public import Sweep.WireCut
public import Sweep.BaseField

/-! # The two incoming labels in the exact compressed film -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Wind.Resolvent
set_option synthInstance.maxSize 512

variable {τ : Type} {p n m L K d : ℕ} [NeZero K] [NeZero p] [Fintype τ]
  [DecidableEq τ] (B : Book τ L K n m p d) (π : Reel p n m)

omit [NeZero p] in
theorem dial_trail (z : Port p n m) :
    Arc (dial π) (levelSet (sectionAt (p := p) (n := n) (m := m) (0,0))) (sectionAt (0,0) (past π z)) z := by
  have ht (a : Fin p) (t : Stamp n m) :
      Arc (dial π) (levelSet (sectionAt (p := p) (n := n) (m := m) (0,0))) (sectionAt (0,0) a) (markPort π t a) := by
    refine tick_induction (A := fun t => Arc (dial π) (levelSet (sectionAt (p := p) (n := n) (m := m) (0,0)))
      (sectionAt (0,0) a) (markPort π t a)) ?_ ?_ t
    · rw [mark_zero]
      exact .start (mem_levelSet _ _)
    intro s hs ih
    have he : tick n m s ≠ (0,0) := fun h =>
      hs ((tick n m).injective (by rw [h]; simp [terminal]))
    rw [show markPort π (tick n m s) a = dial π (markPort π s a) by
      rw [mark_step,ite_eq_right hs]; rfl]
    apply ih.pass
    intro ho
    obtain ⟨b,hb⟩ := from_levelSet (Z := sectionAt (0,0)) ho
    exact he (congrArg Prod.fst hb.symm)
  have hh := ht (past π z) z.1
  rwa [show markPort π z.1 (past π z) = z by simp [markPort,past]] at hh

omit [NeZero p] in
theorem dial_cross (a : Fin p) :
    Arrival (dial π) (levelSet (sectionAt (p := p) (n := n) (m := m) (0,0))) (sectionAt (0,0) a) (sectionAt (0,0) (Mott.turn π a)) := by
  refine ⟨mem_levelSet _ _,?_⟩
  have he : dial π (markPort π (terminal n m) a) = sectionAt (0,0) (Mott.turn π a) := by
    rw [mark_step,ite_eq_left rfl,show tick n m (terminal n m) = (0,0) by simp [terminal],mark_zero]
  have hg := dial_trail π (markPort π (terminal n m) a)
  simp only [past,markPort,symm_apply_apply] at hg
  rw [← he,symm_apply_apply]
  exact hg

def rowLabel : Fin p ↪ activeFilm B :=
  cutEmbedding (Z := sectionAt (0,0)) (B := activeFilm B)
    (fun a => mem_union_left _ (mem_union_left _ (mem_image_of_mem (sectionAt (0,0)) (mem_univ a))))

def pathLabel (c : Toss B.Mark) (x : activeFilm B) :=
  past (B.contacts.replace c π) x

theorem film_map :
    SectionMap (smallCircuit B π) (rowLabel B) (fun c => Mott.turn (B.contacts.replace c π))
      (pathLabel B π) := by
  have he : SectionMap (B.contacts.circuit π) (sectionAt (0,0))
      (fun c => Mott.turn (B.contacts.replace c π)) (fun c => past (B.contacts.replace c π)) := by
    constructor
    · intro c x
      rw [Contacts.circuit_run]
      exact dial_trail _ _
    intro c a
    rw [Contacts.circuit_run]
    exact dial_cross _ _
  exact he.cut (B.contacts.built (dial π)) (active_contacts B π)
    (fun a => mem_union_left _ (mem_union_left _ (mem_image_of_mem (sectionAt (0,0)) (mem_univ a))))

theorem film_pair (c : Toss B.Mark) (i : B.Mark) :
    pathLabel B π c ((smallCircuit B π).left i) ≠
      pathLabel B π c ((smallCircuit B π).right i) := by
  change past (B.contacts.replace c π) (B.contacts.left i) ≠ past (B.contacts.replace c π) (B.contacts.right i)
  rw [past,past,B.contacts.simultaneous i]
  exact fun he => B.contacts.separate i i
    (Prod.ext (B.contacts.simultaneous i) (Equiv.injective _ he))

end Mott.Wind.Resolvent
