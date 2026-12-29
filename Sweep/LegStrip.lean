module

public import Sweep.LegSquare

/-! # Short cycles have no displacement unless a long leg pays for at least half a turn -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep

variable {L n : ℕ} {v g : ℝ}

namespace Kernel

variable {b c C : ℝ} {i k : Label L} {σ τ : Perm L}

variable {R : ℝ} {h : History L n} {U : Finset (Label L)} {m : ℕ}

theorem sum_leg_lift (hv : 0 ≤ v) (hg : 0 ≤ g) (hh : mass v g h ≠ 0)
    (i : Axis) (hu : U ∈ cycles h.1) :
    ∑ j ∈ U, leg h.2.2 i j = (L:ℝ) * (WC h.2.2 i U : ℝ) := by
  rw [leg_total,lifted hv hg h hh i U hu,Int.cast_mul,Int.cast_natCast]

theorem separate_short (hv : 0 ≤ v) (hg : 0 ≤ g) (hh : mass v g h ≠ 0)
    (i : Axis) (hu : U ∈ cycles h.1) (hR : 0 ≤ R) (hm : 2 * R * (m:ℝ) ≤ L)
    (hc : U.card ≤ m) :
    |∑ j ∈ U, leg h.2.2 i j| ≤ 2 * ∑ j ∈ U, |remainder R i h j| := by
  have he := sum_leg_lift hv hg hh i hu
  by_cases hw : WC h.2.2 i U = 0
  · rw [he,hw,Int.cast_zero,mul_zero,abs_zero]
    positivity
  have ht : (L:ℝ) ≤ |∑ j ∈ U, leg h.2.2 i j| := by
    rw [he,abs_mul,Nat.abs_cast]
    exact le_mul_of_one_le_right (by positivity) (one_turn hw)
  have ha : |∑ j ∈ U, shortLeg R i h.2.1 h.1 j| ≤ m*R := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun j _ => local_le hR _ _ _).trans ?_)
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) hR
  have hd := abs_sum_le_sum_abs (remainder R i h) U
  simp only [remainder,sum_sub_distrib] at hd ⊢
  have hz := abs_add_le (∑ j ∈ U, leg h.2.2 i j - ∑ j ∈ U, shortLeg R i h.2.1 h.1 j)
    (∑ j ∈ U, shortLeg R i h.2.1 h.1 j)
  rw [sub_add_cancel] at hz
  linarith only [ht,hm,ha,hd,hz]

theorem separate_all (hv : 0 ≤ v) (hg : 0 ≤ g) (hh : mass v g h ≠ 0)
    (i : Axis) (hR : 0 ≤ R) (hm : 2 * R * (m:ℝ) ≤ L) :
    |(L:ℝ)*(W h.2.2 i:ℝ) - signedLong m h.1 (shortLeg R i h.2.1 h.1)| ≤
      2 * ∑ j, |remainder R i h j| := by
  rw [← turns h.1,Int.cast_sum,mul_sum,signedLong,← Mott.Wind.sum_cycles h.1
    (fun x => shortLeg R i h.2.1 h.1 x * Mott.flag (Mott.Long m h.1 x)),
    ← Mott.Wind.sum_cycles h.1 (fun j => |remainder R i h j|),mul_sum,
    show Mott.Wind.cycles h.1 = cycles h.1 from rfl,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun U hu => ?_)
  have he (j) (hj : j ∈ U) : Mott.orbit h.1 j = U :=
    (mem_filter.mp (show j ∈ univ.filter (fun j => Mott.orbit h.1 j = U)
      from (Mott.Wind.fiber hu).symm ▸ hj)).2
  rw [← sum_leg_lift hv hg hh i hu,sum_congr rfl
    (f := fun j => shortLeg R i h.2.1 h.1 j * Mott.flag (Mott.Long m h.1 j)) (g := fun j =>
    shortLeg R i h.2.1 h.1 j * Mott.flag (m < U.card))
    (fun j hj => by rw [Mott.Long,he j hj])]
  by_cases hc : m < U.card
  · simp only [Mott.flag_one hc,mul_one,← sum_sub_distrib]
    apply le_trans (abs_sum_le_sum_abs (remainder R i h) U)
    exact le_mul_of_one_le_left (by positivity) (by norm_num)
  simp only [Mott.flag_zero hc,mul_zero,sum_const_zero,sub_zero]
  exact separate_short hv hg hh i hu hR hm (not_lt.mp hc)

end Kernel
end Sweep
