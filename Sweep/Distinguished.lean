module

public import Sweep.LabelRates

/-! # Splitting one named particle from all remaining canonical coordinates -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep

variable {L n : ℕ} {v g : ℝ}

namespace Kernel


variable {X : Type} [Fintype X] [DecidableEq X] {w : X → ℝ} {b c : ℝ}

abbrev Remaining (i : X) := {k // k ≠ i}
abbrev Others (i : X) (L : ℕ) := Remaining i → Site L

def join (i : X) (L : ℕ) : Others i L × Site L ≃ (X → Site L) :=
  (Equiv.prodComm _ _).trans (Equiv.piSplitAt i (fun _ => Site L)).symm

def append (i : X) (x : Others i L) (a : Site L) := join i L (x,a)

def omitOne (i : X) (x : X → Site L) : Others i L := fun j => x j

omit [Fintype X] in
@[simp] theorem site_self (i : X) (x : Others i L) (a : Site L) :
    append i x a i = a := by simp [append,join,Equiv.piSplitAt_symm_apply]

omit [Fintype X] in
@[simp] theorem site_other (i : X) (x : Others i L) (a : Site L) (k : Remaining i) :
    append i x a k.val = x k := by simp [append,join,Equiv.piSplitAt_symm_apply,k.property]

omit [Fintype X] in
@[simp] theorem omit_append (i : X) (x : Others i L) (a : Site L) :
    omitOne i (append i x a) = x := funext (site_other i x a)

omit [Fintype X] in
@[simp] theorem restore (i : X) (x : X → Site L) : append i (omitOne i x) (x i) = x :=
  (join i L).apply_symm_apply _

omit [Fintype X] in
theorem append_update (i : X) (x : X → Site L) (a : Site L) :
    append i (omitOne i x) a = Function.update x i a := by
  funext j
  by_cases hj : j = i
  · simp [hj]
  rw [Function.update_of_ne hj]
  exact site_other i _ _ ⟨j,hj⟩

theorem split_sum (i : X) (f : X → ℝ) :
    ∑ j, f j = (∑ k : Remaining i, f k.val) + f i := by
  rw [← sum_erase_add _ _ (mem_univ i)]
  congr 1
  exact sum_subtype _ (by simp) f

theorem population_more (i : X) (x : Others i L) (a y : Site L) :
    population (append i x a) y = population x y + if a = y then 1 else 0 := by
  unfold population
  rw [split_sum i]
  simp only [site_self,site_other]

theorem interactions_more (i : X) (x : Others i L) (a : Site L) :
    interactions (append i x a) = interactions x + population x a := by
  have ee (y : Site L) : population (append i x a) y * (population (append i x a) y - 1) / 2 =
      population x y * (population x y - 1) / 2 + if a = y then population x y else 0 := by
    rw [population_more]
    split <;> ring
  simp [interactions,ee,sum_add_distrib]

theorem hit_self (i : X) (x y : Others i L) (a d : Site L) (c : ℝ) :
    hit c i (append i x a) (append i y d) =
      if x = y then Mott.cubicRates L c a d else 0 := by
  have he : (∀ j, j ≠ i → append i x a j = append i y d j) ↔ x = y := by
    refine ⟨fun h => funext fun k => by simpa using h k.val k.property,?_⟩
    rintro rfl j hj
    simpa using (site_other i x a ⟨j,hj⟩).trans (site_other i x d ⟨j,hj⟩).symm
  simp only [hit,he,site_self]

theorem hit_other (i : X) (x y : Others i L) (a d : Site L) (c : ℝ) (k : Remaining i) :
    hit c k.val (append i x a) (append i y d) = if a = d then hit c k x y else 0 := by
  have he : (∀ j, j ≠ k.val → append i x a j = append i y d j) ↔
      a = d ∧ (∀ l : Remaining i, l ≠ k → x l = y l) := by
    constructor
    · intro h
      exact ⟨by simpa using h i k.property.symm,
        fun l hl => by simpa using h l.val (fun e => hl (Subtype.ext e))⟩
    rintro ⟨rfl,h⟩ j hj
    by_cases hu : j = i
    · simp [hu]
    let l : Remaining i := ⟨j,hu⟩
    exact (site_other i x a l).trans ((h l (fun h => hj (congrArg Subtype.val h))).trans
      (site_other i y a l).symm)
  simp only [hit,he,site_other,ite_and]

end Kernel
end Sweep
