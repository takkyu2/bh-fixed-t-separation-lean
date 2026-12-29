module

public import Sweep.RidgeDrift
public import Sweep.CutLimit

/-! # Physical location and three coordinates on the retained wiring -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Wind.Resolvent
set_option synthInstance.maxSize 512

variable {α : Type} [Fintype α] {f g : Perm α} {x y z a b : α}
  {B P C : Finset α} {q d : α → ℝ}

variable {ι : Type} [Fintype ι] [DecidableEq ι] (D : Switches ι α)
  {i : ι} {c : Toss ι}


open Sweep.Chain

variable {L Q : ℕ} {r : ℝ}

variable {s : α → Site L} {q₃ : Axis → α → ℝ} {J t : ℕ}

open Spray

variable (S : Spray α)

def Embedded (s : α → Site L) (q₃ : Axis → α → ℝ) :=
  (∀ w x, separation (s x) (s (D.run w x)) ≤ 1) ∧
    ∀ i, Lifted D (q₃ i) (location s i) L

def place (s : α → Site L) (B : Finset α) : B → Site L := fun x => s x
def currents (q₃ : Axis → α → ℝ) (B : Finset α) := fun i => datum B (q₃ i)

omit [Fintype α] [Fintype ι] in
theorem live_cubic (he : Embedded D s q₃) (B : Finset α) (c : Toss ι) :
    Cubic (live D B c) (place s B) (currents q₃ B) := by
  refine ⟨?_,fun i => live_lift D (he.2 i) _ _⟩
  intro x y hxy
  change separation (s x) (s y) ≤ 1
  by_cases ht : D.run c x = y.val
  · rw [← ht]; exact he.1 _ _
  by_cases hu : D.run (complement D B c) x = y.val
  · rw [← hu]; exact he.1 _ _
  simp [live,wire,ht,hu] at hxy

omit [Fintype ι] in
theorem compressed_embedded {T : Finset α} (hb : D.Built) (ha : Active D T)
    (he : Embedded D s q₃) (ht : ∀ c z, z ∉ T → s (D.run c z) = s z) :
    Embedded (compressed D hb ha) (place s T) (currents q₃ T) := by
  refine ⟨?_,fun i => compressed_lift D hb ha (he.2 i) ?_⟩
  · intro c x
    change separation (s x) (s (reduced (D.run c) T x)) ≤ 1
    rw [reduced_label s _ (ht c)]
    exact he.1 c _
  intro c z hz
  rw [location,location,ht c z hz]

end Mott.Wind.Resolvent
