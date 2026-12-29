module

public import Sweep.ParcelMotion
public import Sweep.SegmentConj

/-! # Unrestricted cycle profiles and their spatial differences -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Profile
set_option synthInstance.maxSize 512


open BoxGrid Marked Atlas
variable {L p C k a : ℕ} [NeZero L] {u : Occ (Site L) p} {q : Tip (Site L) p}
  {A B : Weighted (Site L)} {x : Site L} {i : Fin p} {R : ℕ} {η θ : ℝ}


def power (q : Tip (Site L) p) (A : Weighted (Site L)) :=
  Spray.squares (orbit q.2) (light q.1 A)

def cycleGap (q : Tip (Site L) p) (A B : Weighted (Site L)) :=
  Spray.squares (orbit q.2) (fun i => light q.1 A i - light q.1 B i)

theorem squares_pos {α β : Type} [Fintype α] [Fintype β] [DecidableEq β] (key : α → β)
    (w : α → ℝ) : 0 ≤ Spray.squares key w := sum_nonneg fun _ _ => sq_nonneg _

omit [NeZero L] in
theorem cycleGap_refl (q : Tip (Site L) p) (A : Weighted (Site L)) :
    cycleGap q A A = 0 := by simp [cycleGap,Spray.squares]

omit [NeZero L] in
theorem cycleGap_symm (q : Tip (Site L) p) (A B : Weighted (Site L)) :
    cycleGap q A B = cycleGap q B A := by
  unfold cycleGap Spray.squares
  exact sum_congr rfl fun _ _ => by rw [sum_sub_distrib,sum_sub_distrib,sub_sq_comm]

omit [NeZero L] in
theorem cycleTriangle (q : Tip (Site L) p) (A B D : Weighted (Site L)) :
    cycleGap q A D ≤ 2*(cycleGap q A B + cycleGap q B D) := by
  simp only [cycleGap,Spray.squares,← sum_add_distrib,mul_sum,sum_sub_distrib]
  refine sum_le_sum fun i _ => ?_
  generalize (∑ j with orbit q.2 j = i, light q.1 A j) = x
  generalize (∑ j with orbit q.2 j = i, light q.1 B j) = y
  generalize (∑ j with orbit q.2 j = i, light q.1 D j) = z
  nlinarith only [sq_nonneg (x-2*y+z)]

theorem mass_square {α β : Type} [Fintype α] [Fintype β] [DecidableEq β] (key : α → β)
    (w : α → ℝ) (hw : ∀ i, 0 ≤ w i) : Spray.squares key w ≤ (∑ i, w i)^2 := by
  rw [Spray.expand,sq,sum_mul]
  refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => ?_) (hw i)
  exact mul_le_of_le_one_right (hw j) (by unfold flag; split <;> norm_num)

omit [NeZero L] in
theorem cycleGap_recover (hc : 0 < C) (q : Tip (Site L) p) (A B : Weighted (Site L)) :
    cycleGap q A B ≤ 3 * (Spray.squares (orbit q.2) (diff q.1 C A B) +
      (loss q.1 C A + loss q.1 C B)) := by
  have ht (D : Weighted (Site L)) := (mass_square (orbit q.2) (rest q.1 C D)
    (rest_nonneg _ _ _)).trans (rest_cost hc q.1 D).2
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (add_le_add (ht A) (ht B))) (by norm_num : (0:ℝ) ≤ 3))
  simp only [cycleGap,Spray.squares,← sum_add_distrib,mul_sum,diff,rest,sum_sub_distrib]
  refine sum_le_sum fun i _ => ?_
  generalize (∑ j with orbit q.2 j = i, light q.1 A j) = x
  generalize (∑ j with orbit q.2 j = i, light q.1 B j) = y
  generalize (∑ j with orbit q.2 j = i, test q.1 C A j) = z
  generalize (∑ j with orbit q.2 j = i, test q.1 C B j) = w
  nlinarith only [sq_nonneg (z-w-(x-z)),sq_nonneg (z-w-(w-y)),sq_nonneg (x-z-(w-y))]


def gap (q : Tip (Site L) p) (A B : Weighted (Site L)) :=
  Spray.focus q.2 (fun i => light q.1 A i - light q.1 B i)

omit [NeZero L] in
theorem gap_cycle (q : Tip (Site L) p) (A B : Weighted (Site L)) :
    cycleGap q A B ≤ gap q A B := le_max_left _ _

omit [NeZero L] in
theorem gap_segment (q : Tip (Site L) p) (A B : Weighted (Site L)) :
    Spray.peak q.2 (fun i => light q.1 A i - light q.1 B i) / 36 ≤ gap q A B :=
  le_max_right _ _

omit [NeZero L] in
theorem gap_pos (q : Tip (Site L) p) (A B : Weighted (Site L)) :
    0 ≤ gap q A B := (squares_pos _ _).trans (gap_cycle _ _ _)

omit [NeZero L] in
theorem gap_refl (q : Tip (Site L) p) (A : Weighted (Site L)) :
    gap q A A = 0 := by simp [gap,Spray.focus,Spray.squares,Spray.peak_zero]

omit [NeZero L] in
theorem gap_symm (q : Tip (Site L) p) (A B : Weighted (Site L)) :
    gap q A B = gap q B A :=
  congrArg₂ max (cycleGap_symm q A B)
    (congrArg (· / (36:ℝ)) (Spray.peak_rev q.2 (light q.1 A) (light q.1 B)))

omit [NeZero L] in
theorem triangle (q : Tip (Site L) p) (A B D : Weighted (Site L)) :
    gap q A D ≤ 2*(gap q A B + gap q B D) := by
  refine max_le ((cycleTriangle q A B D).trans (mul_le_mul_of_nonneg_left
    (add_le_add (gap_cycle _ _ _) (gap_cycle _ _ _)) zero_le_two)) ?_
  linarith only [Spray.peak_two q.2 (light q.1 A) (light q.1 B) (light q.1 D),
    gap_segment q A B,gap_segment q B D]

omit [NeZero L] in
theorem gap_recover (hc : 0 < C) (q : Tip (Site L) p) (A B : Weighted (Site L)) :
    gap q A B ≤ 3 * (Spray.focus q.2 (diff q.1 C A B) +
      (loss q.1 C A + loss q.1 C B)) := by
  refine max_le ((cycleGap_recover hc q A B).trans (mul_le_mul_of_nonneg_left
    (add_le_add_left (le_max_left _ _) _) (by norm_num : (0:ℝ) ≤ 3))) ?_
  have ht (D : Weighted (Site L)) := (Spray.peak_mass q.2 (rest_nonneg q.1 C D)).trans
    (rest_cost hc q.1 D).2
  have hh (D : Weighted (Site L)) := (Spray.peak_pos _ _).trans (ht D)
  have hz := le_max_right (Spray.squares (Spray.group q.2) (diff q.1 C A B))
    (Spray.peak q.2 (diff q.1 C A B) / 36)
  have he := Spray.peak_three q.2 (light q.1 A) (light q.1 B) (test q.1 C A) (test q.1 C B)
  change Spray.peak q.2 (fun i => light q.1 A i - light q.1 B i) ≤
    3 * (Spray.peak q.2 (diff q.1 C A B) +
      (Spray.peak q.2 (rest q.1 C A) + Spray.peak q.2 (rest q.1 C B))) at he
  unfold Spray.focus
  linarith only [he,ht A,ht B,hz,hh A,hh B]

end Mott.Profile
