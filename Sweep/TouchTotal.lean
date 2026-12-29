module

public import Sweep.TouchTable

/-! # A uniform bound for every rectangle in the contact matrix -/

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


variable {d : Toss ι} {U : Finset α}

open Sweep.Chain
variable {L Q m : ℕ} [NeZero L] {s : α → Site L} {u : α → ℝ}

open Sweep.Current Sweep.Bose
variable {q₃ : Axis → α → ℝ} {R δ : ℝ} {j : Axis}

variable {ρ : ℝ} {F : ℕ}

variable {κ : ℝ}

open Spray
variable (S : Spray α) {J N t k n : ℕ} {r η : ℝ}

open TestSet




def touchSum (P : Finset α) (c : Toss ι) (A B : Finset α) :=
  ∑ x ∈ A, ∑ y ∈ B, touchTable D P c x y

def touchLoss (P : Finset α) (m : ℕ) (R ρ : ℝ) :=
  (#P:ℝ)^2 * (R+m) + ρ * Fintype.card α

omit [Fintype ι] in
theorem touchSum_swap (hb : D.Built) (P A B : Finset α) (c : Toss ι) :
    touchSum D P c A B = touchSum D P c B A := by
  unfold touchSum
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => table_symm D hb _ _ _ _

omit [NeZero L] in
theorem touch_line (hb : D.Built) (hQ : 1 ≤ Q) (hx : x ∈ P)
    (ho : openings D s Q m F P c) (hρ : (F:ℝ)*Q ≤ ρ*(L:ℝ)^3) (hp : 0 ≤ ρ)
    (hR : 0 ≤ R) (ht : touchNoise D s Q m P c ≤ R^2) :
    ∑ y ∈ P, |touchTable D P c x y - rowMean D s Q m P c x * spanSize (D.run c) P y| ≤
      #P * (R+m) + ρ * spanSize (D.run c) P x := by
  rw [← sum_erase_add _ _ hx]
  refine add_le_add ?_ ?_
  · refine (sum_le_sum (s := P.erase x) fun _ hy => touch_entry D hx hy ho.2 hR ht).trans ?_
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card (erase_subset _ _)))
      (by positivity)
  obtain ⟨he,hc⟩ := center_event D hx rfl rfl ho.2 hρ hp hQ
  rw [touchTable,ite_eq_left rfl,rowMean,touchZone,he]
  exact touch_diag D hb (ho.1 x hx) hc hp

omit [NeZero L] in
theorem touch_rect (hb : D.Built) (hQ : 1 ≤ Q)
    (ho : openings D s Q m F P c) (hρ : (F:ℝ)*Q ≤ ρ*(L:ℝ)^3) (hp : 0 ≤ ρ)
    (hR : 0 ≤ R) (ht : touchNoise D s Q m P c ≤ R^2)
    (hA : U ⊆ P) (hB : B ⊆ P) :
    |touchSum D P c U B -
      (∑ x ∈ U, rowMean D s Q m P c x) * (∑ y ∈ B, spanSize (D.run c) P y)| ≤
      touchLoss P m R ρ := by
  let q := fun x y => touchTable D P c x y - rowMean D s Q m P c x * spanSize (D.run c) P y
  rw [touchSum,sum_mul,← sum_sub_distrib]
  simp only [mul_sum,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  have hu : ∑ x ∈ U, |∑ y ∈ B, q x y| ≤ ∑ x ∈ P, ∑ y ∈ P, |q x y| := by
    refine (sum_le_sum_of_subset_of_nonneg hA fun _ _ _ => abs_nonneg _).trans ?_
    exact sum_le_sum fun x _ => (abs_sum_le_sum_abs _ _).trans
      (sum_le_sum_of_subset_of_nonneg hB fun _ _ _ => abs_nonneg _)
  refine hu.trans ((sum_le_sum fun x hx => touch_line D hb hQ hx ho hρ hp hR ht).trans ?_)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum,touchLoss,← mul_assoc,← sq]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hp)
  unfold spanSize
  rw [shard_all (f := D.run c) (P := P) rfl]
  exact_mod_cast card_le_univ _

end Mott.Wind.Resolvent
