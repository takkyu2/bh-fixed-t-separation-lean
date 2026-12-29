module

public import Mott.Coefficient

/-! # Deleting a specified family at fixed total charge -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott.Catalogue
set_option synthInstance.maxSize 512


variable {V Ω : Type} [DecidableEq V] [DecidableEq Ω] [Fintype Ω]
  (F : Catalogue V Ω) {w : Ω → ℝ} (Q : Ω → ℤ) (D : Finset V) (A : Finset Ω)

/-- Deletion is injective once A is fixed. No volume factor appears. -/
theorem inclusion (hw : ∀ z, 0 ≤ w z) :
    F.massOn w D (fun B => flag (A ⊆ B) * flag (charge Q B = 0)) ≤
      (∏ z ∈ A, w z) * F.coeff w Q D (-charge Q A) := by
  let E := (F.bags D).filter (fun B => A ⊆ B)
  let f : Finset Ω → Finset Ω := fun B => B \ A
  have hinj : Set.InjOn f E := by
    intro B hB C hC he
    have hb : A ∪ f B = B := union_sdiff_of_subset (mem_filter.mp hB).2
    have hc : A ∪ f C = C := union_sdiff_of_subset (mem_filter.mp hC).2
    exact hb.symm.trans ((congrArg (A ∪ ·) he).trans hc)
  have hsub : E.image f ⊆ F.bags D := by
    intro C hC
    obtain ⟨B,hB,rfl⟩ := mem_image.mp hC
    exact F.bags_subset (mem_filter.mp hB).1 sdiff_subset
  let wt := fun B => (∏ z ∈ B, w z) * flag (charge Q B = -charge Q A)
  calc
    _ = ∑ B ∈ E, (∏ z ∈ B, w z) * flag (charge Q B = 0) := by
      rw [massOn]
      unfold E
      rw [sum_filter]
      apply sum_congr rfl
      intro B _
      unfold flag
      split_ifs <;> simp
    _ = (∏ z ∈ A, w z) * ∑ C ∈ E.image f, wt C := by
      rw [sum_image hinj,mul_sum]
      refine sum_congr rfl fun B hB => ?_
      have hs := (mem_filter.mp hB).2
      have hq : charge Q (f B) = -charge Q A ↔ charge Q B = 0 := by
        have h := sum_sdiff hs (f := Q)
        unfold charge f
        omega
      unfold wt
      rw [hq, ← mul_assoc, mul_comm (∏ z ∈ A, w z), prod_sdiff hs]
    _ ≤ _ := by
      exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
        mul_nonneg (prod_nonneg fun _ _ => hw _) (flag_nonneg _))
        (prod_nonneg fun _ _ => hw _)

theorem fixed_inclusion {C : ℝ} (hw : ∀ z, 0 ≤ w z)
    (h : ∀ q, F.coeff w Q D q ≤ C * F.coeff w Q D 0) :
    F.massOn w D (fun B => flag (A ⊆ B) * flag (charge Q B = 0)) ≤
      (C * F.coeff w Q D 0) * ∏ z ∈ A, w z := by
  rw [mul_comm (C * F.coeff w Q D 0)]
  exact (F.inclusion Q D A hw).trans
    (mul_le_mul_of_nonneg_left (h _) (prod_nonneg fun _ _ => hw _))

end Mott.Catalogue
