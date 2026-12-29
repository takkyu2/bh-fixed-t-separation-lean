module

public import Sweep.Segment

/-! # Only two endpoints contribute to the flux of a segment -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Spray
set_option synthInstance.maxSize 512

variable {α : Type} {f g : Perm α} {x y : α} {I J : Finset α} {w : α → ℝ} {v : ℝ}


theorem Segment.boundary (hs : Segment f I) (hw : ∀ i, |w i| ≤ 1) :
    |(∑ i ∈ I, w i) - ∑ i ∈ I, w (f.symm i)| ≤ 2 := by
  let J := I.image f.symm
  let A := I ∩ J
  have ha : A ⊆ I := inter_subset_left
  have hb : A ⊆ J := inter_subset_right
  have hn (i) (hi : i ∈ I \ A) : f i ∉ I := by
    obtain ⟨hm,hx⟩ := mem_sdiff.mp hi
    exact fun h => hx (mem_inter.mpr ⟨hm,mem_image.mpr ⟨f i,h,by simp⟩⟩)
  have hc : (I \ A).card ≤ 1 := card_le_one.mpr fun i hi j hj =>
    hs.exit i (mem_sdiff.mp hi).1 (hn i hi) j (mem_sdiff.mp hj).1 (hn j hj)
  have hd : (J \ A).card ≤ 1 := by
    rwa [card_sdiff_of_subset ha,← card_image_of_injective I f.symm.injective,
      ← card_sdiff_of_subset hb] at hc
  have he (U : Finset α) (hu : U.card ≤ 1) : |∑ i ∈ U, w i| ≤ 1 := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => hw i).trans ?_)
    simpa using (Nat.cast_le.mpr hu : (U.card:ℝ) ≤ (1:ℕ))
  rw [← sum_image (f := w) f.symm.injective.injOn,← sum_sdiff ha,← sum_sdiff hb,
    add_sub_add_right_eq_sub]
  exact (abs_sub _ _).trans ((add_le_add (he _ hc) (he _ hd)).trans_eq (by norm_num))

variable [Fintype α] [DecidableEq α]
variable (D : Spray α) (f : Perm α) (R B : Finset α)

theorem segment_balance (hs : Segment f I) (hx : x ∈ I) :
    |(∑ i ∈ I, D.p i * signAt R B i) -
      ∑ i ∈ I, D.p i * D.beam f R B (f.symm i)| ≤ 3 := by
  let T := ∑ i ∈ I, D.p i * signAt R B i
  have h (i) (hi : i ∈ I) :
      D.beam f R B i - D.beam f R B (f.symm i) +
        D.p i * D.beam f R B (f.symm i) =
          D.p i * signAt R B i * D.reach f x := by
    rw [← D.reach_eq (hs.along i hi x hx),← D.equation]; ring
  have he := sum_congr rfl h
  rw [sum_add_distrib,sum_sub_distrib,← sum_mul] at he
  have hb := hs.boundary (w := D.beam f R B) fun i =>
    (D.abs_beam _ _ _ _).trans (D.unit _ _).2
  have ht : |T| ≤ ∑ i ∈ I, D.p i := (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => by
    rw [abs_mul,abs_of_nonneg (D.bounds i).1]
    exact mul_le_of_le_one_right (D.bounds i).1 (sign_unit _ _ _))
  have hm : |T*(1-D.reach f x)| ≤ 1 := by
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr (D.unit _ _).2)]
    exact (mul_le_mul_of_nonneg_right ht (sub_nonneg.mpr (D.unit _ _).2)).trans
      (D.miss f x I fun i hi => hs.along i hi x hx)
  unfold T at hm
  rw [abs_le] at hb hm ⊢
  constructor <;> linarith only [he,hb.1,hb.2,hm.1,hm.2]

end Mott.Spray
