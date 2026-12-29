module

public import Sweep.ContactGrid
public import Sweep.SegmentWorld

/-! # Recovering the physical density of a segment from its observed ranks -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Profile
set_option synthInstance.maxSize 512


open BoxGrid Marked Atlas
variable {L p C k a : ℕ} [NeZero L] {u : Occ (Site L) p} {q : Tip (Site L) p}
  {A B : Weighted (Site L)} {x : Site L} {i : Fin p} {R : ℕ} {η θ : ℝ}


open Tip Marks
variable [NeZero p]
  {P : Finset (Fin p)} {v w : Fin p} {n : ℕ}

omit [NeZero L] in
theorem rank_bounds (q : Tip (Site L) p) (A : Weighted (Site L)) (hc : 0 < C)
    (P : Finset (Fin p)) (v : Fin p) (n : ℕ) :
    0 ≤ q.rankMass P v n C A ∧
    q.rankMass P v n C A ≤ intensity q.1 A (start q.2 P n v) ∧
    intensity q.1 A (start q.2 P n v) ≤ q.rankMass P v n C A + (1/C)*energy q.1 A := by
  have hh : intensity q.1 A (start q.2 P n v) =
      ∑ i, light q.1 A i * hit P v n q.2 i := by
    simp [intensity,hit,flag,mul_ite]
  rw [hh,rankMass,transfer,probe_eval]
  refine ⟨A.eval_nonneg fun _ _ => sum_nonneg fun _ _ => flag_nonneg _,?_,?_⟩
  · refine A.eval_mono fun s _ => ?_
    refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => flag_nonneg _
    exact fun i hi => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2.1⟩
  unfold hit
  rw [energy,← Weighted.eval_mul,← Weighted.eval_add]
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
  have he (i) : flag (i ∈ start q.2 P n v) ≤ 1 := by unfold flag; split <;> norm_num
  refine (sum_le_sum fun i _ => he i).trans ?_
  rw [sum_const,nsmul_eq_mul,mul_one,seats_count,one_div,← div_eq_inv_mul,
    le_div_iff₀ (by positivity : (0:ℝ) < C),sq]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (le_of_not_ge hx)) (Nat.cast_nonneg _)


omit [NeZero L] [NeZero p] in
theorem density_product {u v a b t s : ℝ}
    (hu : u ∈ Set.Icc (0:ℝ) 1) (hv : v ∈ Set.Icc (0:ℝ) 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 ≤ t) (hs : 0 ≤ s)
    (hul : u ≤ a+t+s) (hvl : v ≤ b+t+s) (hau : a ≤ u+t) (hbu : b ≤ v+t) :
    |u*v-a*b| ≤ 2*s + 2*t + t^2 := by
  have hu' := hu.2
  have hv' := hv.2
  rw [abs_le]
  constructor
  · linarith only [mul_le_mul hau hbu hb (by linarith only [ha,hau]),
      mul_le_of_le_one_left ht hu',mul_le_of_le_one_left ht hv',hs]
  have hm : u*v ≤ a*b+(t+s)*v+(t+s)*u := by
    by_cases hw : u ≤ t+s
    · linarith only [mul_le_mul_of_nonneg_right hw hv.1,mul_nonneg ha hb,
        mul_nonneg (add_nonneg ht hs) hu.1]
    have hh : 0 ≤ u-(t+s) := by linarith only [hw]
    linarith only [mul_le_mul_of_nonneg_left hvl hh,
      mul_le_mul_of_nonneg_right (show u-(t+s) ≤ a by linarith only [hul]) hb,sq_nonneg (t+s)]
  linarith only [hm,mul_le_of_le_one_right (add_nonneg ht hs) hu',
    mul_le_of_le_one_right (add_nonneg ht hs) hv',sq_nonneg t]

end Mott.Profile
