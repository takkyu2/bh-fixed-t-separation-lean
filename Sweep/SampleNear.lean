module

public import Sweep.SampleLaw

/-! # Counting collisions and nearby marks without restrictions on the cycle types -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Marks
set_option synthInstance.maxSize 512

variable {p n k l r : ℕ} {f g : Wiring p} {P : Finset (Fin p)}
  {x y a b z : Fin p} {i j h : Fin r} {X : Fin r → Fin p} {τ : Wiring r}


theorem approach (f : Wiring p) (n : ℕ) (x : Fin p) :
    (unif (Fin p)).eval (fun y => flag (Short f n x y)) ≤ ((n:ℝ)+1)/p := by
  have ht : univ.filter (Short f n x) ⊆ (range (n+1)).image (fun i => (f^i) x) := by
    intro y hy
    obtain ⟨j,hj,he⟩ := (mem_filter.mp hy).2
    exact mem_image.mpr ⟨j,mem_range.mpr (by omega),he⟩
  have hl := (card_le_card ht).trans (card_image_le.trans_eq (card_range _))
  rw [unif_eval,Fintype.card_fin,Atlas.flag_count]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hl) (by positivity)

theorem apart_error [NeZero p] (f : Wiring p) (n r : ℕ) :
    (unif (Fin r → Fin p)).eval (fun X => flag (¬ Apart X n f)) ≤
      (r:ℝ)^2 * (((n:ℝ)+1)/p) := by
  let D (i j : Fin r) (X : Fin r → Fin p) := flag (i ≠ j ∧ Short f n (X i) (X j))
  let U := unif (Fin r → Fin p)
  have hp (i j X) : 0 ≤ D i j X := flag_nonneg _
  have hs (X) : flag (¬ Apart X n f) ≤ ∑ i, ∑ j, D i j X := by
    by_cases ha : Apart X n f
    · rw [flag_zero (not_not.mpr ha)]
      exact sum_nonneg fun i _ => sum_nonneg fun j _ => hp i j _
    rw [flag_one ha]
    unfold Apart at ha
    push Not at ha
    obtain ⟨i,j,hij,h⟩ := ha
    have he : D i j X = 1 := flag_one ⟨hij,h⟩
    rw [← he]
    exact (single_le_sum (f := fun a => D i a X) (fun a _ => hp _ _ _) (mem_univ j)).trans
      (single_le_sum (fun a _ => sum_nonneg fun b _ => hp a b X) (mem_univ i))
  have hb (i j : Fin r) : U.eval (D i j) ≤ ((n:ℝ)+1)/p := by
    by_cases hij : i = j
    · simp [D,hij,flag,Weighted.eval_const]
      positivity
    unfold U D
    simp only [hij,ne_eq,not_false_eq_true,true_and]
    rw [sample_two hij (fun x y => flag (Short f n x y))]
    exact (unif _).eval_upper (unif_total _) fun x _ => approach f n x
  have hh := U.eval_mono fun X _ => hs X
  rw [U.eval_sum univ (fun i X => ∑ j, D i j X)] at hh
  simp_rw [U.eval_sum univ (fun j X => D _ j X)] at hh
  refine hh.trans ((sum_le_sum fun i _ => sum_le_sum fun j _ => hb i j).trans_eq ?_)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

end Mott.Marks
