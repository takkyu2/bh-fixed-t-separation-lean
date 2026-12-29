module

public import Sweep.RidgeSlot

/-! # Bridge marginal bounds from both orientations -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Sweep.Chain
set_option synthInstance.maxSize 512

variable {X : Type} [Fintype X] {K A : Matrix X X ℝ}
  {x y : X} {u v : X → ℝ} {n m j : ℕ}

variable [DecidableEq X] {P : Matrix X X ℝ} {l h k : ℕ} {F G : X → X → X → ℝ}

theorem pair_nonneg (hp : Markov P) {V : X → X → ℝ} (hv : ∀ x y, 0 ≤ V x y)
    (j k : ℕ) : 0 ≤ twoPoint P j k V :=
  sum_nonneg fun x _ => sum_nonneg fun y _ => mul_nonneg
    (mul_nonneg ((hp.pow j).1 _ _) ((hp.pow k).1 _ _)) (hv x y)

theorem pair_flip (P : Matrix X X ℝ) (j k : ℕ) (V : X → X → ℝ) :
    twoPoint P j k V = twoPoint P k j (fun x y => V y x) := by
  rw [twoPoint,twoPoint,sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring

theorem pair_add (P : Matrix X X ℝ) (j k : ℕ) (U V : X → X → ℝ) :
    twoPoint P j k (fun x y => U x y + V x y) = twoPoint P j k U + twoPoint P j k V := by
  simp only [twoPoint,mul_add,sum_add_distrib]

theorem pair_scale (P : Matrix X X ℝ) (j k : ℕ) (a : ℝ) (V : X → X → ℝ) :
    twoPoint P j k (fun x y => a * V x y) = a * twoPoint P j k V := by
  simp only [twoPoint,mul_sum]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring

theorem pair_first (P : Matrix X X ℝ) (j k : ℕ) (g : X → ℝ) :
    twoPoint P j k (fun x _ => g x) = ∑ x, (P^(j+k)) x x * g x := by
  rw [twoPoint,Nat.add_comm j k,pow_add]
  refine sum_congr rfl fun x _ => ?_
  rw [Matrix.mul_apply,sum_mul]
  exact sum_congr rfl fun y _ => by ring

theorem pair_ends (P : Matrix X X ℝ) {c : ℝ} (g : X → ℝ) (hg : ∀ x, 0 ≤ g x)
    (hm : ∀ x, (P^(j+k)) x x ≤ c) :
    twoPoint P j k (fun x y => g x + g y) ≤ 2*c * ∑ x, g x := by
  rw [pair_add _ _ _ (fun x _ => g x) (fun _ y => g y),pair_first,pair_flip,pair_first,
    Nat.add_comm k j,← two_mul,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ zero_le_two
  rw [mul_sum]
  exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (hm x) (hg x)

end Sweep.Chain
