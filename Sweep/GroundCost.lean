module

public import Sweep.GroundLaw

/-! # First and second factorial moments of the zero mode -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep

variable {L n : ℕ} {v g : ℝ}

namespace Bose

variable {X : Type} [Fintype X] {w : X → ℝ} {m j : ℕ}


def primary (w : X → ℝ) (n : ℕ) := ∑ j ∈ range n, ratio w n j

def groundPairs (w : X → ℝ) (n : ℕ) := ∑ j ∈ range n, (j:ℝ) * ratio w n j

def varCost (w : X → ℝ) (n : ℕ) :=
  ∑ k ∈ range (n+1), portion w n k * ((k:ℝ)-meanCount w n)^2

theorem primary_le (hw : ∀ j, 0 ≤ q w j) (n : ℕ) :
    0 ≤ primary w n ∧ primary w n ≤ n := by
  refine ⟨sum_nonneg fun j _ => (ratio_bounds hw _ _).1,
    (sum_le_sum fun j _ => (ratio_bounds hw n j).2).trans ?_⟩
  simp

theorem cost_nn (hw : ∀ j, 0 ≤ q w j) (n : ℕ) : 0 ≤ varCost w n :=
  sum_nonneg fun _ _ => mul_nonneg (portion_nn hw _ _) (sq_nonneg _)

theorem identity (hw : ∀ j, 0 ≤ q w j) (n : ℕ) :
    2 * groundPairs w n + primary w n =
      varCost w n + 2 * ((n:ℝ)-meanCount w n) * primary w n -
        ((n:ℝ)-meanCount w n)^2 := by
  have he : ((n:ℝ)-meanCount w n)^2 =
      ∑ k ∈ range (n+1), portion w n k * ((n:ℝ)-meanCount w n)^2 := by
    rw [← sum_mul,portion_sum hw,one_mul]
  rw [groundPairs,primary,ground_first,ground_second,varCost,he]
  simp only [mul_sum,← sum_add_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun k _ => ?_
  ring

theorem primary_variance (hw : ∀ j, 0 ≤ q w j) (n : ℕ) :
    (primary w n - ((n:ℝ)-meanCount w n))^2 ≤ varCost w n := by
  have hh : 0 ≤ ∑ k ∈ range (n+1), portion w n k * ((n:ℝ)-k-primary w n)^2 :=
    sum_nonneg fun _ _ => mul_nonneg (portion_nn hw _ _) (sq_nonneg _)
  have he : (∑ k ∈ range (n+1), portion w n k * ((n:ℝ)-k-primary w n)^2) =
      2 * groundPairs w n + primary w n - 2 * primary w n * primary w n +
      (primary w n)^2 := by
    have hx := ground_first w n
    change primary w n = _ at hx
    conv_rhs =>
      rw [groundPairs,ground_second]
      arg 1
      arg 1
      arg 2
      rw [hx]
    conv_rhs =>
      arg 1
      arg 2
      arg 2
      rw [hx]
    conv_rhs =>
      arg 2
      rw [← one_mul ((primary w n)^2),← portion_sum hw n,sum_mul]
    simp only [mul_sum,← sum_add_distrib,← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [he,identity hw] at hh
  linarith only [hh]

theorem primary_error (hw : ∀ j, 0 ≤ q w j) (hn : meanCount w n ≤ n) :
    |primary w n - ((n:ℝ)-meanCount w n)| ≤ Real.sqrt (spreadCount w n) := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt ((primary_variance hw n).trans (portion_spread hw hn))

end Bose
end Sweep
