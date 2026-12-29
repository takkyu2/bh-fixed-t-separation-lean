module

public import Sweep.GeoPeel

/-! # Bounding the sum of possible new exceptional components in a block -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Sweep.Geo
set_option synthInstance.maxSize 512

open Sweep.Bits Sweep.Cluster
variable {S : Type} [Fintype S] [DecidableEq S] {A : S → Finset S}
  {x y : S} {n : ℕ} {C D : Finset (Finset S)}

variable {Ω : Type} [DecidableEq Ω] {X : Ω → Finset S}
  {w : Ω → ℝ} {P R T U B : Finset S} {J K H : Finset Ω}

omit [Fintype S] [DecidableEq Ω] in
theorem touched_cost (hw : ∀ z, 0 ≤ w z) (hf : ∀ x, fee X w H x ≤ toll n) (U : Finset S) :
    ∑ z ∈ touched X U H, charge X w z ≤ toll n * U.card := by
  have hc (z : Ω) : 0 ≤ charge X w z := mul_nonneg (hw z) (Real.exp_pos _).le
  have hb : ∑ x ∈ U, fee X w H x ≤ toll n * U.card := by
    rw [mul_comm,← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun _ _ => hf _
  refine le_trans ?_ hb
  unfold fee
  rw [sum_comm,touched,sum_filter]
  refine sum_le_sum fun z _ => ?_
  have hp (x : S) : 0 ≤ if x ∈ X z then charge X w z else 0 := ite_nonneg (hc _) le_rfl
  split
  next hh =>
    obtain ⟨x,hx,he⟩ := hh
    simpa only [ite_eq_left he] using
      single_le_sum (f := fun x => if x ∈ X z then charge X w z else 0) (fun x _ => hp x) hx
  next => exact sum_nonneg fun x _ => hp x

omit [Fintype S] [DecidableEq Ω] in
theorem sum_any (hw : ∀ z, 0 ≤ w z) (hf : ∀ x, fee X w H x ≤ toll n) (U : Finset S) :
    ∑ J ∈ (touched X U H).powerset, ∏ z ∈ J, charge X w z ≤ Real.exp (toll n*U.card) := by
  refine le_trans ?_ (Real.exp_le_exp.mpr (touched_cost hw hf U))
  rw [Real.exp_sum,← prod_add_one]
  exact prod_le_prod₀ (fun z _ => add_nonneg
    (mul_nonneg (hw z) (Real.exp_pos _).le) zero_le_one) fun z _ => Real.add_one_le_exp _

omit [Fintype S] [DecidableEq Ω] in
theorem queue_length (X : Ω → Finset S) (hx : x ∈ R) (hu : x ∈ U) (B : Finset S)
    (J : Finset Ω) : ((queue X R U B J).card:ℝ) ≤
      R.card - 1 + (B.card:ℝ) + ∑ z ∈ J, ((X z).card:ℝ) := by
  have he : R \ U ⊆ R.erase x := by
    intro y hy
    refine mem_erase.mpr ⟨?_,(mem_sdiff.mp hy).1⟩
    exact fun h => (mem_sdiff.mp hy).2 (h.symm ▸ hu)
  have h₁ := (card_union_le (R \ U ∪ B) (J.biUnion X)).trans
    (Nat.add_le_add ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_le_card he) B.card)) card_biUnion_le)
  have h₂ : (queue X R U B J).card + 1 ≤ R.card + B.card + ∑ z ∈ J, (X z).card := by
    rw [card_erase_of_mem hx] at h₁
    have := card_pos.mpr (show R.Nonempty from ⟨x,hx⟩)
    unfold queue; omega
  have h₃ : ((queue X R U B J).card:ℝ) + 1 ≤ R.card + (B.card:ℝ) + ∑ z ∈ J, ((X z).card:ℝ) :=
    by exact_mod_cast h₂
  linarith

omit [Fintype S] [DecidableEq Ω] in
theorem queue_cost (hw : ∀ z, 0 ≤ w z) (X : Ω → Finset S) (hx : x ∈ R) (hu : x ∈ U)
    (B : Finset S) (J : Finset Ω) (n : ℕ) :
    (∏ z ∈ J, w z) * Real.exp (drift n * (queue X R U B J).card) ≤
      Real.exp (drift n * (R.card - 1 + (B.card:ℝ))) * ∏ z ∈ J, charge X w z := by
  have he := mul_le_mul_of_nonneg_left (queue_length X hx hu B J) (drift_pos n).le
  have hh := mul_le_mul_of_nonneg_right (drift_le n)
    (sum_nonneg (s := J) fun z _ => Nat.cast_nonneg (α := ℝ) (X z).card)
  have hc : drift n * (queue X R U B J).card ≤ drift n * (R.card - 1 + (B.card:ℝ)) +
      ∑ z ∈ J, ((X z).card:ℝ) / 2 := by
    rw [← sum_div]; linarith only [he,hh]
  refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hc)
    (prod_nonneg (s := J) fun z _ => hw z)).trans_eq ?_
  simp only [charge,prod_mul_distrib,Real.exp_add,Real.exp_sum]
  ring

end Sweep.Geo
