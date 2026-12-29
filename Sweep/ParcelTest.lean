module

public import Sweep.ParcelWorld

/-! # A local lower bound for the untruncated collision probability -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Profile
set_option synthInstance.maxSize 512


open BoxGrid Marked Atlas
variable {L p C k a : ℕ} [NeZero L] {u : Occ (Site L) p} {q : Tip (Site L) p}
  {A B : Weighted (Site L)} {x : Site L} {i : Fin p} {R : ℕ} {η θ : ℝ}


open Tip
variable [NeZero p]

omit [NeZero L] in
theorem probe_lower (q : Tip (Site L) p) (A : Weighted (Site L)) (hc : 0 < C) (k : ℕ) :
    q.localMass k A ≤ q.probe C A (fun i => flag (Long k q.2 i)) + (1/C)*energy q.1 A := by
  rw [← counted,transfer,probe_eval,energy,← Weighted.eval_mul,← Weighted.eval_add]
  refine A.eval_mono fun x _ => ?_
  by_cases hx : number q.1 x ≤ C
  · have he : (univ.filter fun i => place q.1 i = x ∧ slotNo q.1 i < C) = seatsAt q.1 x := by
      ext i
      simp only [seatsAt,mem_filter,mem_univ,true_and]
      refine ⟨And.left,fun hi => ⟨hi,?_⟩⟩
      have hv : slotNo q.1 i < number q.1 (place q.1 i) := ((frame q.1) i).2.isLt
      rw [hi] at hv
      exact hv.trans_le hx
    rw [he]
    exact le_add_of_nonneg_right (by positivity)
  refine le_add_of_nonneg_of_le (sum_nonneg fun _ _ => flag_nonneg _) ?_
  have he (i) : flag (Long k q.2 i) ≤ 1 := by unfold flag; split <;> norm_num
  refine (sum_le_sum fun i _ => he i).trans ?_
  rw [sum_const,nsmul_eq_mul,mul_one,seats_count,one_div,← div_eq_inv_mul,
    le_div_iff₀ (by positivity : (0:ℝ) < C),sq]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (le_of_not_ge hx)) (Nat.cast_nonneg _)

omit [NeZero L] in
theorem coord_le (q : Tip (Site L) p) (A : Weighted (Site L)) (C k : ℕ) (D : Finset (Fin p)) :
    q.coord C k A D ≤ ∑ i with orbit q.2 i = D, light q.1 A i := by
  have hh : (∑ i with orbit q.2 i = D, light q.1 A i) =
      ∑ i, light q.1 A i * cycleAt q.2 i D := by simp [cycleAt,flag,mul_ite,sum_filter]
  rw [hh,coord,probe_eval,transfer]
  refine A.eval_mono fun x _ => ?_
  refine (sum_le_sum fun i _ => mul_le_of_le_one_left (flag_nonneg (orbit q.2 i = D))
    (show flag (Long k q.2 i) ≤ 1 by unfold flag; split <;> norm_num)).trans ?_
  exact sum_le_sum_of_subset_of_nonneg
    (fun i hi => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2.1⟩)
    (fun _ _ _ => flag_nonneg _)

omit [NeZero L] in
theorem local_lower (q : Tip (Site L) p) (A : Weighted (Site L))
    (hc : 0 < C) (k : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    2*y*q.localMass k A - y^2 ≤
      2*power q A + (-1)*q.sumLink C k A + (2*y*(1/C))*energy q.1 A := by
  have he : (∑ D, q.coord C k A D ^ 2) ≤ power q A := by
    refine sum_le_sum fun D _ => pow_le_pow_left₀ ?_ (coord_le q A C k D) 2
    exact probe_nonneg _ _ _ fun _ => mul_nonneg (flag_nonneg _) (flag_nonneg _)
  rw [link_gram]
  linarith only [he,mul_le_mul_of_nonneg_left (probe_lower q A hc k)
    (show 0 ≤ 2*y by positivity),
    sq_nonneg (q.probe C A (fun i => flag (Long k q.2 i)) - y)]

end Mott.Profile
