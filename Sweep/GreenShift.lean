module

public import Sweep.GreenAngle

/-! # The three-dimensional low-mode convolution estimate -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep.Current

open Bose
variable {L n : ℕ} [NeZero L] {R v g : ℝ} {k l : Site L}


theorem in_low (k : Site L) (R : ℝ) : k ∈ low L R ↔ R^2 ≤ green k := by
  rw [low,mem_filter,green,← one_div,le_div_iff₀ (mass_pos k),and_iff_right (mem_univ _)]

theorem maximal (U : Equiv.Perm (Site L)) (R : ℝ) :
    ∑ k ∈ low L R, green (U k) ≤ ∑ k ∈ low L R, green k := by
  let f := fun k : Site L => max (green k - R^2) 0
  have he : ∑ k ∈ low L R, f k = ∑ k, f k := by
    refine sum_subset (subset_univ _) fun k _ hk => max_eq_right ?_
    exact sub_nonpos.mpr (le_of_not_ge fun h => hk ((in_low k R).mpr h))
  have hh : ∑ k ∈ low L R, f (U k) ≤ ∑ k ∈ low L R, f k := by
    rw [he,← Equiv.sum_comp U f]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => le_max_right _ _
  have hr : ∑ k ∈ low L R, (green (U k)-R^2) ≤ ∑ k ∈ low L R, (green k-R^2) := by
    refine (sum_le_sum fun k _ => le_max_left (green (U k)-R^2) 0).trans (hh.trans_eq ?_)
    exact sum_congr rfl fun k hk => max_eq_left (sub_nonneg.mpr ((in_low k R).mp hk))
  rwa [sum_sub_distrib,sum_sub_distrib,sub_le_sub_iff_right] at hr

theorem convolution (hr : 0 < R) (hl : R ≤ L) (q : Site L) :
    (∑ k ∈ low L R, green k * green (q-k)) ≤
      32008 * ((L^3:ℕ):ℝ) / R * green q := by
  have h : (∑ k ∈ low L R, green (q-k)) ≤ ∑ k ∈ low L R, green k :=
    maximal (Equiv.subLeft q) R
  have hu (k : Site L) :
      green k * green (q-k) ≤ 2 * green q * (green k + green (q-k)) := by
    simpa only [add_sub_cancel] using product_green k (q-k)
  refine (sum_le_sum fun k _ => hu k).trans ?_
  rw [← mul_sum,sum_add_distrib]
  have ht := low_mass L hr hl
  refine (mul_le_mul_of_nonneg_left (add_le_add ht (h.trans ht))
    (mul_nonneg zero_le_two (green_pos q).le)).trans_eq ?_
  ring

theorem full_mass (L : ℕ) [NeZero L] :
    (∑ k : Site L, green k) ≤ 8003 * ((L^3:ℕ):ℝ) := by
  have h := low_mass L zero_lt_one (by exact_mod_cast NeZero.one_le)
  rw [div_one] at h
  rw [← sum_add_sum_compl (low L 1) green]
  refine (add_le_add h (show (∑ k ∈ (low L 1)ᶜ, green k) ≤ ((L^3:ℕ):ℝ) from ?_)).trans_eq ?_
  · refine (sum_le_card_nsmul _ _ 1 ?_).trans ?_
    · exact fun k hk => le_of_not_ge fun hg => (mem_compl.mp hk)
        ((in_low _ _).mpr (by simpa using hg))
    rw [nsmul_eq_mul,mul_one]
    exact Nat.cast_le.mpr ((card_le_univ _).trans_eq (Mott.site_card L))
  · ring

end Sweep.Current
