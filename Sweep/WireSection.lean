module

public import Sweep.VisitArc
public import Sweep.DyeTrap
public import Sweep.CutReward

/-! # Following a switch through different realizations of a return permutation -/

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

def levelSet (Z : Fin p ↪ α) := univ.image Z

omit [Fintype α] in
@[simp] theorem mem_levelSet (Z : Fin p ↪ α) (a : Fin p) : Z a ∈ levelSet Z :=
  mem_image_of_mem _ (mem_univ _)

omit [Fintype α] in
theorem from_levelSet (hx : x ∈ levelSet Z) : ∃ a, Z a = x := by
  obtain ⟨a,_,ha⟩ := mem_image.mp hx
  exact ⟨a,ha⟩

structure SectionMap (D : Switches ι α) (Z : Fin p ↪ α) (σ : Toss ι → Wiring p)
    (u : Toss ι → α → Fin p) : Prop where
  trail : ∀ c x, Arc (D.run c) (levelSet Z) (Z (u c x)) x
  cross : ∀ c a, Arrival (D.run c) (levelSet Z) (Z a) (Z (σ c a))

namespace SectionMap
variable (h : SectionMap D Z σ u)
include h

omit [Fintype α] in
theorem origin (c : Toss ι) (a : Fin p) : u c (Z a) = a :=
  Z.injective ((h.trail c _).stop (mem_levelSet _ _))

omit [Fintype α] in
theorem advance (c : Toss ι) (x : α) :
    u c (D.run c x) = u c x ∨ u c (D.run c x) = σ c (u c x) := by
  by_cases hx : D.run c x ∈ levelSet Z
  · have ha : Arrival (D.run c) (levelSet Z) (Z (u c x)) (D.run c x) :=
      ⟨hx,by rw [symm_apply_apply]; exact h.trail _ _⟩
    exact .inr (by rw [ha.unique (h.cross c _),h.origin])
  exact .inl (Z.injective ((h.trail _ _).unique ((h.trail c x).pass hx)))

theorem target (c : Toss ι) (a : Fin p) : nextPin (D.run c) (levelSet Z) (Z a) = Z (σ c a) :=
  (next_arrival _ (mem_levelSet _ _)).unique (h.cross c a)

theorem strand (c : Toss ι) (x y : α) :
    (D.run c).SameCycle x y ↔ (σ c).SameCycle (u c x) (u c y) := by
  constructor
  · intro he
    refine follow (A := fun z => (σ c).SameCycle (u c x) (u c z)) .rfl he ?_
    intro z hz
    rcases h.advance c z with ht|ht
    · rwa [ht]
    rwa [ht,Perm.sameCycle_apply_right]
  intro he
  refine (h.trail c x).same.symm.trans (Perm.SameCycle.trans ?_ (h.trail c y).same)
  exact follow (A := fun j => (D.run c).SameCycle (Z (u c x)) (Z j)) .rfl he
    fun j hj => hj.trans (h.cross c j).same

theorem detects (hc : Apart {i} c d) (hd : c i ≠ d i) (ha : σ d a ≠ σ c a) :
    u c (D.left i) = a ∨ u c (D.right i) = a := by
  by_contra! hn
  have ht := Marks.uncrossed (D.toggle i c d hc hd) (h.trail c _) (h.trail c _)
    (Z.injective.ne hn.1.symm) (Z.injective.ne hn.2.symm)
  rw [h.target,h.target] at ht
  exact ha (Z.injective ht)

theorem switched (hc : Apart {i} c d) (hd : c i ≠ d i)
    (hn : u c (D.left i) ≠ u c (D.right i)) :
    σ d (u c (D.left i)) = σ c (u c (D.right i)) ∧
    σ d (u c (D.right i)) = σ c (u c (D.left i)) := by
  have ht := D.toggle i c d hc hd
  have hl := Marks.rerouted ht (h.trail c _) (h.trail c _) (Z.injective.ne hn)
  have hr := Marks.rerouted ht.swap (h.trail c _) (h.trail c _) (Z.injective.ne hn.symm)
  rw [h.target,h.target] at hl hr
  exact ⟨Z.injective hl,Z.injective hr⟩

theorem arms (e : SectionMap E W σ v) (hn : u c (D.left i) ≠ u c (D.right i)) :
    (v c (E.left i) = u c (D.left i) ∧ v c (E.right i) = u c (D.right i)) ∨
    (v c (E.left i) = u c (D.right i) ∧ v c (E.right i) = u c (D.left i)) := by
  let d := fun j => if j = i then !(c j) else c j
  have hc : Apart {i} c d := fun j hj => by simp [d,show j ≠ i by simpa using hj]
  have hd : c i ≠ d i := by cases ht : c i <;> simp [d,ht]
  obtain ⟨hl,hr⟩ := h.switched hc hd hn
  have hl' := e.detects hc hd (hl ▸ (σ c).injective.ne hn.symm :
    σ d (u c (D.left i)) ≠ σ c (u c (D.left i)))
  have hr' := e.detects hc hd (by rw [hr]; exact (σ c).injective.ne hn :
    σ d (u c (D.right i)) ≠ σ c (u c (D.right i)))
  rcases hl' with h₁|h₁ <;> rcases hr' with h₂|h₂
  · exact (hn (h₁.symm.trans h₂)).elim
  · exact .inl ⟨h₁,h₂⟩
  · exact .inr ⟨h₂,h₁⟩
  exact (hn (h₁.symm.trans h₂)).elim

end SectionMap

end Mott.Wind.Resolvent
