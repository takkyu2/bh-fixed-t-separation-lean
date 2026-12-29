module

public import Sweep.RidgeFar

/-! # Insertion at a marked interval of an oriented bridge -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Sweep.Chain
set_option synthInstance.maxSize 512

variable {X : Type} [Fintype X] {K A : Matrix X X ℝ}
  {x y : X} {u v : X → ℝ} {n m j : ℕ}

variable [DecidableEq X] {P : Matrix X X ℝ} {l h k : ℕ} {F G : X → X → X → ℝ}

def slot (P : Matrix X X ℝ) (j k : ℕ) (F : X → X → X → ℝ) :=
  ∑ x, ∑ y, ∑ z, (P^j) y x * (P^k) z y * F x y z

def twoPoint (P : Matrix X X ℝ) (j k : ℕ) (V : X → X → ℝ) :=
  ∑ x, ∑ y, (P^j) y x * (P^k) x y * V x y

def insertion (P : Matrix X X ℝ) (j k : ℕ) (A : Matrix X X ℝ) :=
  ∑ x, ∑ z, A x z * (P^(k+j)) z x

theorem slot_fixed (P A : Matrix X X ℝ) (j k : ℕ) :
    slot P j k (fun x _ z => A x z) = insertion P j k A := by
  rw [slot,insertion,pow_add]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  rw [Matrix.mul_apply,mul_sum]
  exact sum_congr rfl fun y _ => by ring

theorem slot_pair (P : Matrix X X ℝ) (j h k : ℕ) (V : X → X → ℝ) :
    slot P j k (fun x y z => V x y * (P^h) x z) = twoPoint P j (h+k) V := by
  rw [slot,twoPoint,pow_add]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [Matrix.mul_apply,mul_sum,sum_mul]
  exact sum_congr rfl fun z _ => by ring

theorem slot_last (P : Matrix X X ℝ) (j h k : ℕ) (V : X → X → ℝ) :
    slot P j k (fun x y z => V z y * (P^h) x z) = twoPoint P (j+h) k V := by
  rw [slot,twoPoint,pow_add,sum_comm,sum_comm (f := fun z y => (P^j * P^h) y z * (P^k) z y * V z y)]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  rw [Matrix.mul_apply,sum_mul,sum_mul]
  exact sum_congr rfl fun x _ => by ring

theorem slot_add (P : Matrix X X ℝ) (j k : ℕ) (F G : X → X → X → ℝ) :
    slot P j k (fun x y z => F x y z + G x y z) = slot P j k F + slot P j k G := by
  simp only [slot,mul_add,sum_add_distrib]

theorem slot_sub (P : Matrix X X ℝ) (j k : ℕ) (F G : X → X → X → ℝ) :
    slot P j k (fun x y z => F x y z - G x y z) = slot P j k F - slot P j k G := by
  simp only [slot,mul_sub,sum_sub_distrib]

theorem slot_abs (hp : Markov P) (hh : ∀ x y z, |F x y z| ≤ G x y z) :
    |slot P j k F| ≤ slot P j k G := by
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ =>
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ =>
      (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z _ => ?_)))
  have ht := mul_nonneg ((hp.pow j).1 y x) ((hp.pow k).1 z y)
  rw [abs_mul,abs_of_nonneg ht]
  exact mul_le_mul_of_nonneg_left (hh x y z) ht

end Sweep.Chain
