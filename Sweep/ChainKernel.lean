module

public import Sweep.FlowReal

/-! # Counting-measure contractions for a finite directed chain -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Sweep.Chain
set_option synthInstance.maxSize 512

variable {X : Type} [Fintype X] {K A : Matrix X X ℝ}
  {x y : X} {u v : X → ℝ} {n m j : ℕ}

def Markov (K : Matrix X X ℝ) := (∀ x y, 0 ≤ K x y) ∧
  (∀ x, ∑ y, K x y = 1) ∧ ∀ y, ∑ x, K x y = 1

def energy (K : Matrix X X ℝ) (u : X → ℝ) :=
  ∑ x, ∑ y, K x y * (u x - u y)^2

def square (u : X → ℝ) := ∑ x, u x ^ 2

theorem square_pos (u : X → ℝ) : 0 ≤ square u := sum_nonneg fun _ _ => sq_nonneg _

theorem Markov.flip (h : Markov K) : Markov Kᵀ :=
  ⟨fun _ _ => h.1 _ _,h.2.2,h.2.1⟩

theorem energy_flip (K : Matrix X X ℝ) (u : X → ℝ) :
    energy Kᵀ u = energy K u := by
  rw [energy,energy,sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [transpose_apply,sub_sq_comm]

theorem Markov.energy_pos (h : Markov K) (u : X → ℝ) : 0 ≤ energy K u :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg (h.1 _ _) (sq_nonneg _)

theorem Markov.invariant (h : Markov K) (u : X → ℝ) : ∑ x, (K *ᵥ u) x = ∑ x, u x := by
  simp only [mulVec,dotProduct]
  rw [sum_comm]
  simp only [← sum_mul,h.2.2,one_mul]

theorem Markov.row_eval (h : Markov K) (f : X → ℝ) :
    ∑ x, ∑ y, K x y * f x = ∑ x, f x := by
  simp only [← sum_mul,h.2.1,one_mul]

theorem Markov.square_step (h : Markov K) (u : X → ℝ) : square (K *ᵥ u) ≤ square u := by
  have he := h.invariant (fun x => u x ^ 2)
  rw [square,square,← he]
  refine sum_le_sum fun x _ => ?_
  have hh : 0 ≤ ∑ y, K x y * (u y - (K *ᵥ u) x)^2 :=
    sum_nonneg fun _ _ => mul_nonneg (h.1 _ _) (sq_nonneg _)
  let a := (K *ᵥ u) x
  have he' : (∑ y, K x y * (u y - a)^2) =
      (K *ᵥ (fun y => u y^2)) x - (K *ᵥ u) x ^ 2 := by
    have ha : ∑ y, K x y * u y = a := rfl
    have hh' (y) : K x y * (u y - a)^2 =
        K x y * u y ^ 2 - 2 * a * (K x y * u y) + K x y * a^2 := by ring
    simp only [hh',sum_add_distrib,sum_sub_distrib,← sum_mul,← mul_sum,ha,h.2.1]
    change _ = (∑ y, K x y * u y ^ 2) - a ^ 2
    ring
  exact sub_nonneg.mp (he' ▸ (show 0 ≤ ∑ y, K x y * (u y - a)^2 from hh))

end Sweep.Chain
