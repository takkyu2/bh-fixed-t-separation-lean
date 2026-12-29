module

public import Mott.Board

/-! # Clipping the hopping penalty at 33 for physical layers of width 512 to 576 -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott
set_option synthInstance.maxSize 512


variable {S : Type} [Fintype S] [DecidableEq S] {K n m : ℕ} [NeZero K]
  {h t w : ℝ} {B C : Matrix S S ℝ}

/-- The time discarded here only increases the nonnegative diagonal part of the cost. -/
theorem clipped_cost {z : Tape S K n} (hz : Linked z)
    (hh : |h| ≤ 3/8) (hw : 264 ≤ ((n+1:ℕ):ℝ)*t) :
    (active z).card * ((264:ℝ)/16) ≤ ∑ i, cost h t 264 (z i) := by
  have hu : 264/((n+1:ℕ):ℝ) ≤ t :=
    (div_le_iff₀ (by positivity)).mpr ((mul_comm _ t) ▸ hw)
  refine (layer_cost (w := 264) hz hh (by positivity) (mul_div_cancel₀ _ (by positivity)).symm).trans ?_
  refine sum_le_sum fun i _ => add_le_add_left ?_ _
  refine sum_le_sum fun a _ => div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hu (atom_nonneg hh _)) (by norm_num)

theorem Dominated.clipped_strip (hd : Dominated B C 264) (ht : 0 ≤ t)
    (hw : 264 ≤ ((n+1:ℕ):ℝ) * t) (hh : |h| ≤ 3 / 8)
    (hb : ∀ x y, 0 ≤ B x y) (hc : ∀ x y, 0 ≤ C x y) (hc₀ : ∀ x, C x x = 0)
    (z : Tape S K n) :
    (strip K n B h t).wt z ≤ Real.exp (-((active z).card * (264 / 16))) *
      (refStrip K n (active z) C h t).wt z := by
  have hw' : (0:ℝ) ≤ 264 := by norm_num
  have hm : (micro K B h t).Match z ↔ Linked z := Iff.rfl
  have hm' : (refMicro K (active z) C h t).Match z ↔ Linked z := Iff.rfl
  simp only [strip, refStrip, Record.block, hm, hm']
  split
  · rename_i hz
    have hp := prod_le_prod₀ (s := univ)
      (fun i _ => drawWeight_nonneg (h := h) hb ht (z i))
      (fun i _ => hd.substep ht hw' hb hc hc₀ (active z) (z i)
        (fun a ha => ((not_active.mp ha) i).1))
    rw [prod_mul_distrib, ← Real.exp_sum, sum_neg_distrib] at hp
    exact hp.trans (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (neg_le_neg (clipped_cost hz hh hw)))
      (prod_nonneg fun _ _ => refMicro_nonneg hc ht _))
  · simp


theorem clipped_saving (k : ℕ) (hu : w ≤ 576) :
    Real.exp (-((k : ℝ) * (264 / 16))) * (2 * Real.exp (w / 128)) ^ k ≤
      Real.exp (-11 * k) := by
  have he : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_right he (Real.exp_pos (w/128)).le) k) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add,← Real.exp_nat_mul,← Real.exp_add,Real.exp_le_exp]
  nlinarith only [mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg (α := ℝ) k)]

theorem clipped_marked (hd : Dominated B C 264) (ht : 0 ≤ t)
    (hw : w = ((n+1:ℕ):ℝ) * t) (hw' : 512 ≤ w) (hu : w ≤ 576) (hh : |h| ≤ 3 / 8)
    (hb : ∀ x y, 0 ≤ B x y) (hc : ∀ x y, 0 ≤ C x y) (hc₀ : ∀ x, C x x = 0)
    (hcs : ∀ x, ∑ y, C x y ≤ 1 / 256) (A : Finset S) :
    ∑ z : Tape S K n, (if active z = A then
        Real.exp (localPop A (input (z 0))) * (strip K n B h t).wt z else 0) ≤
      Real.exp (-11 * A.card) := by
  refine le_trans ?_ (clipped_saving A.card hu)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (refStrip_marked (K := K) A hc hcs ht hh hw hw') (Real.exp_pos _).le)
  rw [mul_sum]
  refine sum_le_sum fun z _ => ?_
  split
  · rename_i ha
    subst A
    rw [mul_left_comm (Real.exp (-_))]
    exact mul_le_mul_of_nonneg_left (hd.clipped_strip ht (by linarith) hh hb hc hc₀ z) (Real.exp_pos _).le
  · exact mul_nonneg (Real.exp_pos _).le
      (mul_nonneg (Real.exp_pos _).le (refStrip_nonneg hc ht z))


theorem clipped_support (hd : Dominated B C 264) (ht : 0 ≤ t)
    (hw : w = ((n+1:ℕ):ℝ) * t) (hw' : 512 ≤ w) (hu : w ≤ 576) (hh : |h| ≤ 3 / 8)
    (hb : ∀ x y, 0 ≤ B x y) (hc : ∀ x y, 0 ≤ C x y) (hc₀ : ∀ x, C x x = 0)
    (hcs : ∀ x, ∑ y, C x y ≤ 1 / 256) (A : Finset (Cell S m)) {g : Join S} (hg : Mild g) :
    supportSum K n B h t g A ≤ Real.exp (-11 * A.card) := by
  let f := fun (j : Fin (m+1)) (z : Tape S K n) =>
    if active z = face A j then mark z * (strip K n B h t).wt z else 0
  have hf (j : Fin (m+1)) (z : Tape S K n) : 0 ≤ f j z := by
    dsimp [f]
    split
    · exact mul_nonneg (zero_le_one.trans (mark_ge _)) (strip_nonneg hb ht z)
    · exact le_rfl
  calc
    _ ≤ ∑ z : Film S K n m, ∏ j, f j (z j) := by
      refine sum_le_sum fun z _ => ?_
      simp only [f, prod_ite_zero, mem_univ, true_implies, ← support_eq]
      split
      · exact marked_product hb ht hg z
      · exact le_rfl
    _ = ∏ j, ∑ z, f j z := (Fintype.prod_sum f).symm
    _ ≤ ∏ j, Real.exp (-11 * (face A j).card) := by
      refine prod_le_prod₀ (fun _ _ => sum_nonneg fun _ _ => hf _ _) fun j _ => ?_
      refine le_trans ?_ (clipped_marked (K := K) hd ht hw hw' hu hh hb hc hc₀ hcs (face A j))
      exact sum_le_sum fun z _ => by
        dsimp only [f]
        split
        · rename_i he; simp only [mark, he, beginTape, le_refl]
        · exact le_rfl
    _ = _ := by rw [← Real.exp_sum, ← mul_sum, ← Nat.cast_sum, face_sum]


theorem clipped_tilt {L : ℕ} (hL : 2 ≤ L) {r a : ℝ}
    (hr : 0 ≤ r) (hr' : r ≤ rateRadius 264) (i : Axis) (ha : |a| ≤ 3)
    (ht : 0 ≤ t) (hw : w = ((n+1:ℕ):ℝ) * t) (hw' : 512 ≤ w) (hu : w ≤ 576) (hh : |h| ≤ 3 / 8)
    (A : Finset (Cell (Site L) m)) {g : Join (Site L)} (hg : Mild g) :
    supportSum K n (tiltedRates L r i a) h t g A ≤ Real.exp (-11 * A.card) := by
  apply clipped_support (tilted_dominated L hr hr' i ha) ht hw hw' hu hh (tilted_nonneg hr i a)
    (traffic_nonneg (fun _ => by norm_num)) (traffic_diag hL _) _ A hg
  intro x
  exact (cubicRates_sum (by norm_num : (0:ℝ) ≤ 1 / 1536) x).trans (by norm_num)


/-- Either the original bound or a uniform lower hopping cost on a shorter interval. -/
def RateOK (r w : ℝ) := r ≤ rateRadius w ∨ (w ≤ 576 ∧ r ≤ rateRadius 264)

theorem activity_small {L : ℕ} {r a : ℝ} (n : ℕ) (hL : 3 ≤ L) (hr : 0 ≤ r)
    (hr' : RateOK r w) (hw : 512 ≤ w) (hh : |h| ≤ 3/8)
    (A : Finset (Cell (Site L) m)) (i : Axis) (ha : |a| ≤ 3)
    {g : Join (Site L)} (hg : Mild g) :
    activity K n (tiltedRates L r i a) h w g A ≤ Real.exp (-11 * A.card) := by
  rcases hr' with hs | ⟨hu,hs⟩
  · refine (activity_bound (K := K) n hL hr hs hw hh A i ha hg).2.trans
      (Real.exp_le_exp.mpr ?_)
    exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
  rw [activity_eq]
  exact clipped_tilt (by omega) hr hs i ha (div_nonneg (by linarith) (by positivity))
    (mul_div_cancel₀ _ (by positivity)).symm hw hu hh A hg

end Mott
