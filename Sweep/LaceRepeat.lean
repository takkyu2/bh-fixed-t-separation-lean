module

public import Sweep.LaceRow

/-! # Loss from a repeated length sample or a current carried by a sampled mark -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Wind.Resolvent.Lace
set_option synthInstance.maxSize 512

variable {α : Type} {x y z a b : α} {T P : Finset α}
  {q l : α → ℝ} {d n : ℕ} {δ : ℝ}


def penalty (u : Fin d → P) (q : α → ℝ) :=
  flag ((tokens u).card ≠ d) * squares P q + squares (tokens u) q

theorem penalty_nn (u : Fin d → P) (q : α → ℝ) : 0 ≤ penalty u q :=
  add_nonneg (mul_nonneg (flag_nonneg _) (squares_nn ..)) (squares_nn ..)

theorem tokens_cons (i : P) (u : Fin d → P) :
    tokens (Fin.cons i u : Fin (d+1) → P) = insert i.val (tokens u) := by
  ext a
  simp only [tokens,mem_image,mem_univ,true_and,mem_insert]
  constructor
  · rintro ⟨j,rfl⟩
    cases j using Fin.cases with
    | zero => simp
    | succ k => exact .inr ⟨k,by simp⟩
  rintro (rfl|⟨j,rfl⟩)
  · exact ⟨0,by simp⟩
  exact ⟨j.succ,by simp⟩

theorem penalty_cons (i : P) (u : Fin d → P) (q : α → ℝ) :
    penalty (Fin.cons i u : Fin (d+1) → P) q ≤
      penalty u q + flag (i.val ∈ tokens u) * squares P q + q i.val^2 := by
  rw [penalty,penalty,tokens_cons]
  by_cases hi : i.val ∈ tokens u
  · rw [insert_eq_of_mem hi,flag_one hi,one_mul]
    have ht := mul_le_of_le_one_left (squares_nn P q)
      (flag_unit ((tokens u).card ≠ d+1)).2
    have hh := mul_nonneg (flag_nonneg ((tokens u).card ≠ d)) (squares_nn P q)
    linarith only [ht,hh,sq_nonneg (q i.val)]
  rw [card_insert_of_notMem hi,Ne,Ne,Nat.succ.injEq,flag_zero hi]
  unfold squares
  rw [sum_insert hi]
  exact le_of_eq (by ring)

theorem weighted_spot (hl : ∀ i ∈ P, l i ≤ δ) (hd : 0 ≤ δ) (u : Fin d → P) :
    ∑ i : P, l i * flag (i.val ∈ tokens u) ≤ d*δ := by
  change ∑ i ∈ P.attach, l i * flag (i.val ∈ tokens u) ≤ _
  rw [sum_attach P (fun i => l i * flag (i ∈ tokens u)),masked (token_subset u)]
  refine (sum_le_sum (fun i hi => hl _ (token_subset u hi))).trans ?_
  rw [sum_const,nsmul_eq_mul]
  have ht : (tokens u).card ≤ d := card_image_le.trans (by simp)
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ht) hd

theorem penalty_one (hl : ∀ i ∈ P, 0 ≤ l i) (hl' : ∀ i ∈ P, l i ≤ δ)
    (hd : 0 ≤ δ) (hm : ∑ i ∈ P, l i ≤ 1) (u : Fin d → P) (q : α → ℝ) :
    ∑ i : P, l i * penalty (Fin.cons i u : Fin (d+1) → P) q ≤
      penalty u q + (d+1:ℝ)*δ*squares P q := by
  have h₁ : ∑ i : P, l i ≤ 1 := (sum_attach P l).trans_le hm
  have h₂ := weighted_spot hl' hd u
  have h₃ : ∑ i : P, l i * q i ^ 2 ≤ δ*squares P q := by
    refine (sum_le_sum (fun (i : P) _ => mul_le_mul_of_nonneg_right
      (hl' i i.property) (sq_nonneg _))).trans_eq ?_
    rw [← mul_sum]; exact congrArg (δ * ·) (sum_attach P (fun i => q i ^ 2))
  refine (sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left
    (penalty_cons i u q) (hl i i.property))).trans ?_
  simp only [mul_add,sum_add_distrib,← mul_assoc,← sum_mul]
  linarith only [mul_le_mul_of_nonneg_right h₁ (penalty_nn u q),
    mul_le_mul_of_nonneg_right h₂ (squares_nn P q),h₃]

theorem penalty_total (hl : ∀ i ∈ P, 0 ≤ l i) (hl' : ∀ i ∈ P, l i ≤ δ)
    (hd : 0 ≤ δ) (hm : ∑ i ∈ P, l i ≤ 1) (d : ℕ) (q : α → ℝ) :
    (∑ u : Fin d → P, ticket l u * penalty u q) ≤ (d:ℝ)^2*δ*squares P q := by
  induction d with
  | zero => simp [penalty,tokens,squares,flag]
  | succ d ih =>
    have ht : ∑ u : Fin d → P, ticket l u ≤ 1 := by
      rw [ticket_sum]
      exact pow_le_one₀ (sum_nonneg hl) hm
    have he (u : Fin d → P) (i : P) :
        ticket l (Fin.cons i u : Fin (d+1) → P) = ticket l u * l i := by
      simp [ticket,Fin.prod_univ_succ,mul_comm]
    have hs := squares_nn P q
    rw [← (Fin.consEquiv (fun _ : Fin (d+1) => ↥P)).sum_comp,Fintype.sum_prod_type,sum_comm]
    simp only [Fin.consEquiv_apply,he,mul_assoc,← mul_sum]
    refine (sum_le_sum (fun u _ => mul_le_mul_of_nonneg_left
      (penalty_one hl hl' hd hm u q) (ticket_pos hl u))).trans ?_
    simp only [mul_add,sum_add_distrib,← sum_mul,Nat.cast_succ]
    linarith only [ih,mul_le_mul_of_nonneg_right ht
      (show 0 ≤ ((d:ℝ)+1)*δ*squares P q by positivity),show 0 ≤ (d:ℝ)*δ*squares P q by positivity]

end Mott.Wind.Resolvent.Lace
