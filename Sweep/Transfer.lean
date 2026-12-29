module

public import Sweep.TagSector

/-! # Multiplicative exit estimate with a cyclic endpoint weight -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott.Tags
set_option synthInstance.maxSize 512

variable {I A : Type} [Fintype I] [DecidableEq I] {n m : ℕ} {E F : I → ℝ} {D : ℝ}
    {U V H U' V' H' : Matrix I I ℝ}

/-- The second bound accounts for paths that have already left a ball and the
    remaining paths with their endpoint potential. -/
structure Transfer (E F : I → ℝ) (D : ℝ) (U V H : Matrix I I ℝ) : Prop where
  lower : ∀ i j, 0 ≤ V i j
  upper : ∀ i j, V i j ≤ U i j
  nn : ∀ i j, 0 ≤ H i j
  free : ∀ i j, E j * U i j ≤ E i * H i j
  paid : ∀ i j, E j * (D * (U i j - V i j) + F j * V i j) ≤ E i * F i * H i j

omit [DecidableEq I] in
theorem Transfer.mul (hd : 0 ≤ D) (h : Transfer E F D U V H)
    (g : Transfer E F D U' V' H') : Transfer E F D (U*U') (V*V') (H*H') := by
  constructor <;> intro i j <;> simp only [Matrix.mul_apply,mul_sum,← sum_sub_distrib,← sum_add_distrib]
  · exact sum_nonneg fun l _ => mul_nonneg (h.lower _ _) (g.lower _ _)
  · exact sum_le_sum fun l _ => mul_le_mul (h.upper _ _) (g.upper _ _) (g.lower _ _)
      ((h.lower _ _).trans (h.upper _ _))
  · exact sum_nonneg fun l _ => mul_nonneg (h.nn _ _) (g.nn _ _)
  · refine sum_le_sum fun l _ => ?_
    calc
      _ = U i l * (E j * U' l j) := by ring
      _ ≤ U i l * (E l * H' l j) :=
        mul_le_mul_of_nonneg_left (g.free _ _) ((h.lower _ _).trans (h.upper _ _))
      _ = E l * U i l * H' l j := by ring
      _ ≤ E i * H i l * H' l j := mul_le_mul_of_nonneg_right (h.free _ _) (g.nn _ _)
      _ = _ := by ring
  · refine sum_le_sum fun l _ => ?_
    calc
      _ = D * (U i l - V i l) * (E j * U' l j) +
          V i l * (E j * (D * (U' l j - V' l j) + F j * V' l j)) := by ring
      _ ≤ D * (U i l - V i l) * (E l * H' l j) + V i l * (E l * F l * H' l j) :=
        add_le_add (mul_le_mul_of_nonneg_left (g.free _ _) (mul_nonneg hd
          (sub_nonneg.mpr (h.upper _ _)))) (mul_le_mul_of_nonneg_left (g.paid _ _) (h.lower _ _))
      _ = E l * (D * (U i l - V i l) + F l * V i l) * H' l j := by ring
      _ ≤ E i * F i * H i l * H' l j := mul_le_mul_of_nonneg_right (h.paid _ _) (g.nn _ _)
      _ = _ := by ring

end Mott.Tags

