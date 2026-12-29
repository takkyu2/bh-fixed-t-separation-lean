module

public import Sweep.LaceRepeat

/-! # The winding coefficient left by averaging over ordered length samples -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Wind.Resolvent.Lace
set_option synthInstance.maxSize 512

variable {α : Type} {x y z a b : α} {T P : Finset α}
  {q l : α → ℝ} {d n : ℕ} {δ : ℝ}


theorem row_estimate (u : Fin d → P) (q : α → ℝ) :
    |row P (tokens u) q - excess d * squares P q| ≤
      2*(∑ x ∈ P, q x)^2 + (9*(d:ℝ)+1)*penalty u q := by
  have ht := row_gap (token_subset u) q
  have h : |excess (tokens u).card - excess d| ≤ flag ((tokens u).card ≠ d) := by
    by_cases he : (tokens u).card = d
    · rw [he,sub_self,abs_zero]; exact flag_nonneg _
    rw [flag_one he,abs_le]
    obtain ⟨h₁,h₂⟩ := excess_unit (tokens u).card
    obtain ⟨h₃,h₄⟩ := excess_unit d
    constructor <;> linarith only [h₁,h₂,h₃,h₄]
  have hh : (tokens u).card ≤ d := card_image_le.trans (by simp)
  have he : |excess (tokens u).card * squares P q - excess d * squares P q| ≤
      flag ((tokens u).card ≠ d) * squares P q := by
    rw [← sub_mul,abs_mul,abs_of_nonneg (squares_nn ..)]
    exact mul_le_mul_of_nonneg_right h (squares_nn ..)
  refine (abs_sub_le _ (excess (tokens u).card * squares P q) _).trans
    ((add_le_add ht he).trans ?_)
  have hi := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hh : ((tokens u).card:ℝ) ≤ d)
    (squares_nn (tokens u) q)
  have hn := mul_nonneg (Nat.cast_nonneg d)
    (mul_nonneg (flag_nonneg ((tokens u).card ≠ d)) (squares_nn P q))
  unfold penalty
  linarith only [hi,hn,squares_nn (tokens u) q]

def correction (d : ℕ) := (9*(d:ℝ)+1)*(d:ℝ)^2

theorem correction_nn (d : ℕ) : 0 ≤ correction d := by unfold correction; positivity

theorem weighted_row (hl : ∀ i ∈ P, 0 ≤ l i) (hl' : ∀ i ∈ P, l i ≤ δ)
    (hd : 0 ≤ δ) (hm : ∑ i ∈ P, l i ≤ 1) (d : ℕ) (q : α → ℝ) :
    |(∑ u : Fin d → P, ticket l u * row P (tokens u) q) -
      (∑ x ∈ P, l x)^d * (excess d*squares P q)| ≤
    2*(∑ x ∈ P, q x)^2 + correction d*δ*squares P q := by
  rw [← ticket_sum,sum_mul,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun u _ =>
    show |ticket l u * row P (tokens u) q - ticket l u * (excess d * squares P q)| ≤
      ticket l u * (2*(∑ x ∈ P, q x)^2 + (9*(d:ℝ)+1)*penalty u q) from ?_)).trans ?_)
  · rw [← mul_sub,abs_mul,abs_of_nonneg (ticket_pos hl u)]
    exact mul_le_mul_of_nonneg_left (row_estimate u q) (ticket_pos hl u)
  simp only [mul_add,mul_left_comm (ticket l _) (9*(d:ℝ)+1),sum_add_distrib,
    ← sum_mul,← mul_sum,ticket_sum]
  refine add_le_add (mul_le_of_le_one_left (by positivity) (pow_le_one₀ (sum_nonneg hl) hm)) ?_
  exact (mul_le_mul_of_nonneg_left (penalty_total hl hl' hd hm d q)
    (show 0 ≤ 9*(d:ℝ)+1 by positivity)).trans_eq (by unfold correction; ring)

variable [Fintype α] {f : Perm α}

def leading (f : Perm α) (P : Finset α) (l q : α → ℝ) (d : ℕ) :=
  flow l (mesh f P)^d * (excess d*arcPower f P q)

theorem independent_gap (hl : ∀ i, 0 ≤ l i) (hm : flow l univ ≤ 1)
    (h : ∀ i ∈ P, arc f P l i ≤ δ) (hd : 0 ≤ δ) (q : α → ℝ) (d : ℕ) :
    |independent f P l q d - leading f P l q d| ≤
      2*flow q (mesh f P)^2 + correction d*δ*arcPower f P q := by
  have he : independent f P l q d = ∑ u : Fin d → P,
      ticket (arc f P l) u * row P (tokens u) (arc f P q) := by
    simp only [independent,row,score,mul_sum,div_eq_mul_inv,actual,witnesses,mul_assoc]
  have hs : ∑ x ∈ P, arc f P l x ≤ 1 := by
    rw [sum_arcs]; exact (flow_unit hl hm _).2
  rw [he,leading,← sum_arcs,← sum_arcs f P q]
  exact weighted_row (fun i _ => receipt_pos hl _ _ _) h hd hs d _

end Mott.Wind.Resolvent.Lace
