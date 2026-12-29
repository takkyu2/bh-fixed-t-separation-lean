module

public import Sweep.LaceCount

/-! # A two-charge expansion with signed cancellation outside the length sample -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Wind.Resolvent.Lace
set_option synthInstance.maxSize 512

variable {α : Type} {x y z a b : α} {T P : Finset α}
  {q l : α → ℝ} {d n : ℕ} {δ : ℝ}


def row (P T : Finset α) (q : α → ℝ) :=
  ∑ x ∈ P, ∑ y ∈ P, q x * q y * actual T x y

def squares (P : Finset α) (q : α → ℝ) := ∑ x ∈ P, q x ^ 2

theorem squares_nn (P : Finset α) (q : α → ℝ) : 0 ≤ squares P q :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem masked (h : T ⊆ P) (a : α → ℝ) :
    ∑ x ∈ P, a x * flag (x ∈ T) = ∑ x ∈ T, a x := by
  rw [← sum_subset h (f := fun x => a x * flag (x ∈ T))
    (fun _ _ hx => by rw [flag_zero hx,mul_zero])]
  exact sum_congr rfl fun x hx => by rw [flag_one hx,mul_one]

theorem masked_count (h : T ⊆ P) : ∑ x ∈ P, flag (x ∈ T) = (T.card:ℝ) := by
  simpa using masked h (fun _ => 1)

theorem masked_rows (h : T ⊆ P) (q : α → ℝ) :
    ∑ x ∈ P, ∑ y ∈ P, (4*(flag (x ∈ T) * flag (y ∈ T))*(q x^2+q y^2)) =
      8*T.card*squares T q := by
  have he (x y : α) : 4*(flag (x ∈ T)*flag (y ∈ T))*(q x^2+q y^2) =
      4*((q x^2*flag (x ∈ T))*flag (y ∈ T) +
        flag (x ∈ T)*(q y^2*flag (y ∈ T))) := by ring
  simp only [he,← mul_sum,sum_add_distrib,← sum_mul]
  rw [masked_count h,masked h (fun i => q i ^ 2)]
  unfold squares
  ring

theorem row_diagonal (x : α) (hx : x ∈ P) (q : α → ℝ) :
    ∑ y ∈ P, q x * q y * flag (x = y) = q x^2 := by
  rw [sum_eq_single_of_mem x hx,flag_one rfl,mul_one,sq]
  exact fun y _ hy => by rw [flag_zero (Ne.symm hy),mul_zero]

theorem simple_sum (h : T ⊆ P) (q : α → ℝ) :
    ∑ x ∈ P, ∑ y ∈ P, q x * q y * simple T x y =
      base T.card * (∑ x ∈ P, q x)^2 + excess T.card *
        (squares P q + 2*(∑ x ∈ T, q x)*(∑ x ∈ P, q x)) := by
  have he (x y : α) : q x * q y * simple T x y =
      base T.card * (q x*q y) + excess T.card * (q x*q y*flag (x = y) +
        (q x*flag (x ∈ T))*q y + q x*(q y*flag (y ∈ T))) := by unfold simple; ring
  have hd := sum_congr (s₁ := P) rfl (fun x hx => row_diagonal x hx q)
  simp only [he,← mul_sum,sum_add_distrib]
  rw [hd,masked h q,← sum_mul,← sum_mul,← sum_mul,masked h q]
  unfold squares
  ring

theorem row_gap (h : T ⊆ P) (q : α → ℝ) :
    |row P T q - excess T.card*squares P q| ≤
      2*(∑ x ∈ P, q x)^2 + 9*T.card*squares T q := by
  let X := ∑ x ∈ P, ∑ y ∈ P, q x*q y*simple T x y
  have hx : |row P T q-X| ≤ 8*T.card*squares T q := by
    rw [← masked_rows h]
    unfold row X
    simp only [← sum_sub_distrib]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ =>
      (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => count_error T q x y))
  let A := ∑ x ∈ P, q x
  let B := ∑ x ∈ T, q x
  have hb : B^2 ≤ T.card*squares T q := sq_sum_le_card_mul_sum_sq
  obtain ⟨h₁,h₂⟩ := base_unit T.card
  obtain ⟨h₃,h₄⟩ := excess_unit T.card
  have ht : |2*B*A| ≤ B^2+A^2 := abs_le.mpr
    ⟨by linarith only [sq_nonneg (A+B)],by linarith only [sq_nonneg (A-B)]⟩
  have he : |X - excess T.card*squares P q| ≤ A^2 + (B^2+A^2) := by
    rw [show X = _ from simple_sum h q,mul_add (excess _),← add_assoc,add_sub_right_comm,
      add_sub_cancel_right]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_of_nonneg (by positivity)]
      exact mul_le_of_le_one_left (sq_nonneg _) h₂
    rw [abs_mul,abs_of_nonneg h₃]
    exact (mul_le_of_le_one_left (abs_nonneg _) h₄).trans ht
  refine (abs_sub_le _ X _).trans ?_
  change _ ≤ 2*A^2 + _
  linarith only [hx,he,hb]

end Mott.Wind.Resolvent.Lace
