module

public import Sweep.IdealReflection

/-! # Single-cycle reflection preserves every free word, including its closing seam -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep

variable {L n : ℕ} {v g : ℝ}

namespace Bose

variable {X : Type} [Fintype X] {w : X → ℝ} {m j : ℕ}


variable (A : Finset (Label L))

def changePoint (j : Label L) (x : Site L) := if j ∈ A then reflectPoint x else x

def changeConfig (x : Config L) : Config L := fun j => changePoint A j (x j)

def changeEvent : Event L → Event L
  | none => none
  | some (e,j) => some (if j ∈ A then reflectEdge e else e,j)

def changeWord (w : Word L n) : Word L n := changeEvent A ∘ w

theorem config_twice : Function.Involutive (changeConfig A) := by
  intro x
  funext j
  unfold changeConfig changePoint
  split_ifs <;> simp [reflect_twice]

theorem event_twice (e : Event L) : changeEvent A (changeEvent A e) = e := by
  rcases e with _|⟨e,j⟩
  · rfl
  by_cases hj : j ∈ A <;> simp [changeEvent,hj,edge_twice]

theorem word_twice : Function.Involutive (changeWord A (n := n)) := by
  intro w
  funext a
  exact event_twice _ _

theorem change_step (e : Event L) (x : Config L) :
    advance (changeConfig A x) (changeEvent A e) = changeConfig A (advance x e) := by
  rcases e with _|⟨e,j⟩
  · rfl
  funext a
  by_cases ha : a = j
  · subst a
    by_cases hj : j ∈ A <;>
      simp [advance,changeConfig,changePoint,changeEvent,hj,reflect_dst]
  simp [advance,changeConfig,changePoint,changeEvent,ha]

theorem change_rate (e : Event L) (v : ℝ) (x : Config L) :
    rate v 0 (changeConfig A x) (changeEvent A e) = rate v 0 x e := by
  rcases e with _|⟨e,j⟩
  · simp [rate,changeEvent]
  have he : Function.Injective (reflectPoint (L := L)) :=
    Function.Involutive.injective reflect_twice
  by_cases hj : j ∈ A <;>
    simp [rate,changeConfig,changePoint,changeEvent,hj,reflect_src,he.eq_iff]

theorem changed_weight (v : ℝ) (w : Word L n) (x : Config L) :
    weight v 0 (changeConfig A x) (changeWord A w) = weight v 0 x w := by
  unfold weight changeWord
  rw [← List.map_ofFn]
  generalize List.ofFn w = l
  induction l generalizing x with
  | nil => rfl
  | cons e l ih =>
    simp only [List.map_cons,List.foldr_cons,change_step,change_rate,ih]

theorem changed_finish (w : Word L n) (x : Config L) :
    (List.ofFn (changeWord A w)).foldl advance (changeConfig A x) =
      changeConfig A ((List.ofFn w).foldl advance x) := by
  unfold changeWord
  rw [← List.map_ofFn]
  generalize List.ofFn w = l
  induction l generalizing x with
  | nil => rfl
  | cons e l ih =>
    simp only [List.map_cons,List.foldl_cons,change_step,ih]

variable {A} {σ : Perm L}

theorem changed_seam (hA : A ∈ cycles σ) (x : Config L) :
    changeConfig A x ∘ σ = changeConfig A (x ∘ σ) := by
  have he : A.image σ = A := Mott.Wind.cycle_map hA
  funext j
  have hj : σ j ∈ A ↔ j ∈ A := by
    conv_lhs => rw [← he]
    simp [mem_image,σ.injective.eq_iff]
  simp only [changeConfig,changePoint,Function.comp_apply,hj]

theorem changed_mass (hA : A ∈ cycles σ) (v : ℝ) (w : Word L n) (x : Config L) :
    mass v 0 (σ,changeConfig A x,changeWord A w) = mass v 0 (σ,x,w) := by
  simp only [mass,changed_weight,changed_finish,changed_seam hA,(config_twice A).injective.eq_iff]


end Bose
end Sweep
