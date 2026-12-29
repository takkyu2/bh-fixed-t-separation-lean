module

public import Sweep.SpaceAnnuli

/-! # Trace on one representative per level at all box scales -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Sweep.Chain
set_option synthInstance.maxSize 512

open Current
open Mott (separation sep_triangle sep_symm sep_self)
variable {L R T : ℕ} [NeZero L] {a b c : Site L} {f : Site L → ℝ}
variable {Y : Type} [Fintype Y] {p : Y → Site L}

theorem Thin.initial (h : Thin a p) (f : Site L → ℝ) :
    ∑ i, (f (p i) - smoothAt 3 f (p i))^2 ≤ 60000000 * testSize f := by
  have hh (i : Y) : (f (p i) - smoothAt 3 f (p i))^2 ≤ osc 3 f (p i) := by
    have hc : (1:ℝ) ≤ (#(near (p i) 3):ℝ) := by
      exact_mod_cast (show 1 ≤ #(near (p i) 3) from card_pos.mpr ⟨_,at_center _ _⟩)
    have hx := (le_mul_of_one_le_left (sq_nonneg _) hc).trans (sample_sq 3 f (p i) (f (p i)))
    simp_rw [sub_sq_comm _ (f (p i))] at hx
    exact hx
  refine (sum_le_sum fun i _ => hh i).trans ?_
  rw [← sum_image h.injective.injOn]
  refine (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ =>
    osc_nonneg _ _ _).trans ((osc_sum (by norm_num : 0 < 3) f).trans ?_)
  norm_num
  exact mul_le_mul (by norm_num) (test_grid f) (grid_pos f) (by norm_num)

theorem Thin.scales (h : Thin a p) (hr : 1 ≤ R) (hl : R ≤ L) {j : ℕ} (hj : L ≤ 2^j*R)
    (f : Site L → ℝ) :
    ∑ i, smoothAt (3*R) f (p i)^2 ≤ ((j:ℝ)+1)^2 * (60000000 * testSize f) := by
  have hn := test_nonneg f
  induction j generalizing R with
  | zero =>
    rw [pow_zero,one_mul] at hj
    rw [le_antisymm hl hj]
    norm_num
    exact (h.terminal f).trans (mul_le_mul_of_nonneg_right (by norm_num) hn)
  | succ j ih =>
    let T := min L (2*R)
    have ht : R ≤ T := le_min hl (by omega)
    have hs : L ≤ 2^j * T := by
      rw [pow_succ,mul_assoc] at hj
      unfold T
      rw [mul_min_of_nonneg _ _ (Nat.zero_le _)]
      exact le_min (Nat.le_mul_of_pos_left _ (by positivity)) hj
    have hh := h.annulus hr hl ht (min_le_right _ _) f
    have hu := ih (hr.trans ht) (min_le_left _ _) hs
    have hv := square_triangle univ
      (fun i => smoothAt (3*R) f (p i) - smoothAt (3*T) f (p i))
      (fun i => smoothAt (3*T) f (p i)) zero_le_one (by positivity : 0 ≤ (j:ℝ)+1)
      (by positivity : 0 ≤ 60000000 * testSize f) (by simpa using hh) hu
    simp only [sub_add_cancel] at hv
    rw [Nat.cast_succ,add_comm ((j:ℝ)+1) 1]
    exact hv

theorem Thin.trace (h : Thin a p) {j : ℕ} (hj : L ≤ 2^j) (f : Site L → ℝ) :
    ∑ i, f (p i)^2 ≤ ((j:ℝ)+2)^2 * (60000000 * testSize f) := by
  have hn := test_nonneg f
  have hs := h.scales (le_refl 1) (NeZero.pos L) (j := j) (by rwa [mul_one]) f
  have ht := square_triangle univ (fun i => f (p i)-smoothAt 3 f (p i))
    (fun i => smoothAt 3 f (p i)) zero_le_one (by positivity : 0 ≤ (j:ℝ)+1)
    (by positivity : 0 ≤ 60000000 * testSize f) (by simpa using h.initial f) hs
  simp only [sub_add_cancel] at ht
  exact ht.trans_eq (by ring)

end Sweep.Chain
