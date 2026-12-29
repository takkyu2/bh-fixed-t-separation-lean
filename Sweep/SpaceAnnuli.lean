module

public import Sweep.SpaceLine

/-! # Each doubling of the averaging radius costs bounded trace energy -/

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

set_option maxHeartbeats 800000 in
theorem Thin.annulus (h : Thin a p) (hr : 1 ≤ R) (hl : R ≤ L)
    (ht : R ≤ T) (hu : T ≤ 2*R) (f : Site L → ℝ) :
    ∑ i, (smoothAt (3*R) f (p i) - smoothAt (3*T) f (p i))^2 ≤ 60000000 * testSize f := by
  let S := 3*R+3*T
  have hp : 0 < (R:ℝ) := Nat.cast_pos.mpr hr
  have hb (i : Y) :
      (R:ℝ)^6 * (smoothAt (3*R) f (p i)-smoothAt (3*T) f (p i))^2 ≤
        ∑ x ∈ near (p i) (3*R), osc S f x := by
    have h₁ : (R:ℝ)^3 ≤ (#(near (p i) (3*R)):ℝ) := by exact_mod_cast near_lower (p i) hl
    have h₂ : near (p i) (3*R) ⊆ near (p i) (3*T) := fun _ hx =>
      in_near.mpr ((in_near.mp hx).trans (by omega))
    rw [show (R:ℝ)^6 = (R:ℝ)^3 * (R:ℝ)^3 by ring]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul h₁ (h₁.trans (Nat.cast_le.mpr (card_le_card h₂)))
      (by positivity) (by positivity)) (sq_nonneg _)).trans (difference_sq _ _ _ _)
  have hh := (sum_le_sum (s := univ) fun i _ => hb i).trans
    (overlap (Q := 2*(3*R)+1) (fun i => near (p i) (3*R)) (by
      intro x
      convert h.sparse (3*R) x using 1
      apply congrArg Finset.card
      ext i
      simp only [mem_filter]) (osc S f) (osc_nonneg S f))
  rw [← mul_sum] at hh
  apply le_of_mul_le_mul_left _ (pow_pos hp 6)
  have h₁ : ((2*(3*R)+1:ℕ):ℝ) ≤ 7*R := by exact_mod_cast (show 2*(3*R)+1 ≤ 7*R by omega)
  have h₂ : (S:ℝ) ≤ 9*R := by exact_mod_cast (show S ≤ 9*R by unfold S; omega)
  have hs := osc_sum (R := S) (by unfold S; omega) f
  have hn := test_nonneg f
  refine hh.trans ((mul_le_mul h₁ (hs.trans (mul_le_mul (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Nat.cast_nonneg _) h₂ 5) (by norm_num)) (test_grid f)
      (grid_pos f) (by positivity))) (sum_nonneg fun _ _ => osc_nonneg _ _ _)
      (by positivity)).trans ?_)
  linarith only [mul_nonneg (pow_nonneg hp.le 6) hn]

end Sweep.Chain
