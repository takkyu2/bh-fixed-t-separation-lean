module

public import Sweep.GeoEvent

/-! # First arrival layers and normalized predecessor weights -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Sweep.Geo
set_option synthInstance.maxSize 512

open Sweep.Bits
variable {S : Type} {A : S → Finset S} {f : ℕ → S} {u : S} {i j k n : ℕ}

variable [DecidableEq S] {C : Finset (Finset S)}
variable {x y z : S}

def Joined (A : S → Finset S) (C : Finset (Finset S)) (x y : S) :=
  y ∈ A x ∧ ({x,y} : Finset S) ∈ C

def ball (A : S → Finset S) (C : Finset (Finset S)) (x : S) : ℕ → S → Prop
  | 0, y => y = x
  | n+1, y => ball A C x n y ∨ ∃ z, ball A C x n z ∧ Joined A C z y

def Layer (A : S → Finset S) (C : Finset (Finset S)) (x : S) (n : ℕ) (y : S) :=
  ball A C x n y ∧ ∀ j < n, ¬ball A C x j y

structure Shortest (A : S → Finset S) (C : Finset (Finset S)) (x : S)
    (f : ℕ → S) (n : ℕ) : Prop where
  level : ∀ i ≤ n, Layer A C x i (f i)
  path : ∀ i < n, Joined A C (f i) (f (i+1))

theorem Joined.rev (h : Joined A C x y) (hA : Network A) : Joined A C y x :=
  ⟨hA.symm h.1,by rw [pair_comm]; exact h.2⟩

theorem layer_zero : Layer A C x 0 y ↔ y = x := by simp [Layer,ball]

theorem Layer.unique (hy : Layer A C x j y) (hz : Layer A C x i y) : j = i := by
  exact le_antisymm (le_of_not_gt fun h => hy.2 _ h hz.1) (le_of_not_gt fun h => hz.2 _ h hy.1)

theorem Layer.previous (hy : Layer A C x (j+1) y) (h : Joined A C z y)
    (hz : ball A C x j z) : Layer A C x j z := by
  exact ⟨hz,fun i hi he => hy.2 (i+1) (by omega)
    (by rw [ball]; exact .inr ⟨z,he,h⟩)⟩

theorem Layer.exists_previous (hy : Layer A C x (j+1) y) :
    ∃ z, Layer A C x j z ∧ Joined A C z y := by
  have h := hy.1
  rw [ball] at h
  obtain ⟨z,hz,he⟩ := h.resolve_left (hy.2 _ (by omega))
  exact ⟨z,hy.previous he hz,he⟩

theorem Shortest.route (h : Shortest A C x f n) : Route A f n :=
  ⟨fun i hi => (h.path i hi).1,fun i hi j hj he =>
    (h.level i hi).unique (he.symm ▸ h.level j hj)⟩

theorem Shortest.paid (hA : Network A) (h : Shortest A C x f n) :
    skeleton A f n C = 1 := by
  refine prod_eq_one fun j hj => prod_eq_one fun i hi => mask_one ?_
  obtain ⟨hij,he⟩ := mem_inner.mp hi
  have h₁ := Nat.le_of_lt_succ (mem_range.mp hj)
  constructor
  · intro hc
    by_contra hh
    exact (h.level j h₁).2 (i+1) (by omega) (by
      rw [ball]
      exact .inr ⟨f i,(h.level i (by omega)).1,
        ⟨hA.symm he,by rw [pair_comm]; exact hc⟩⟩)
  intro e
  rw [wire,pair_comm,show j = i+1 by omega]
  exact (h.path i (by omega)).2

variable [Fintype S]

def parents (A : S → Finset S) (C : Finset (Finset S)) (x : S) (i : ℕ) (y : S) :=
  univ.filter fun z => Layer A C x i z ∧ Joined A C z y

theorem in_parents : z ∈ parents A C x i y ↔ Layer A C x i z ∧ Joined A C z y := by
  simp [parents]

def fraction (A : S → Finset S) (C : Finset (Finset S)) (x : S) (i : ℕ) (y : S) : ℝ :=
  1 / (parents A C x i y).card

theorem fraction_nonneg (A : S → Finset S) (C : Finset (Finset S)) (x : S) (i : ℕ) (y : S) :
    0 ≤ fraction A C x i y := by unfold fraction; positivity

theorem Layer.has_parents (hy : Layer A C x (j+1) y) : 0 < (parents A C x j y).card := by
  obtain ⟨z,hz,he⟩ := hy.exists_previous
  exact card_pos.mpr ⟨z,in_parents.mpr ⟨hz,he⟩⟩

theorem Layer.fraction_le (hy : Layer A C x (j+1) y) : fraction A C x j y ≤ 1 := by
  exact div_le_self zero_le_one (by exact_mod_cast hy.has_parents)

def share (A : S → Finset S) (x : S) (f : ℕ → S) (n : ℕ) (C : Finset (Finset S)) : ℝ :=
  ∏ i ∈ range n, fraction A C x i (f (i+1))

def reward (A : S → Finset S) (x : S) (f : ℕ → S) (n : ℕ) (C : Finset (Finset S)) : ℝ :=
  if Shortest A C x f n then share A x f n C else 0

theorem reward_nonneg (A : S → Finset S) (x : S) (f : ℕ → S) (n : ℕ)
    (C : Finset (Finset S)) : 0 ≤ reward A x f n C :=
  ite_nonneg (prod_nonneg fun _ _ => fraction_nonneg _ _ _ _ _) le_rfl

end Sweep.Geo
