module

public import Sweep.LegStrip
public import Sweep.BalanceSum

/-! # Separating the common winding and the signed discrepancy at the level of histories -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep

variable {L n : ℕ} {v g : ℝ}

namespace Kernel

variable {b c C : ℝ} {i k : Label L} {σ τ : Perm L}

variable {R : ℝ} {h : History L n} {m : ℕ}

def boundedLeg (R : ℝ) (d : Axis) (u w : Site L) := localStep R d u w / R

theorem boundedLeg_le (hR : 0 < R) (d : Axis) (u w : Site L) :
    |boundedLeg R d u w| ≤ 1 := by
  rw [boundedLeg,abs_div,abs_of_pos hR,div_le_one hR]
  exact local_le hR.le d u w

theorem measure_step (hR : 0 < R) (hL : 0 < L) (m : ℕ) (d : Axis) (u : Config L)
    (f : Perm L) :
    (R^2 * ((L^3:ℕ):ℝ)^2) * Mott.Marks.signedBias (boundedLeg R d) m u f =
      (signedLong m f (shortLeg R d u f))^2 - 2 * quad f (shortLeg R d u f) := by
  rw [mul_assoc,measured_quad hL]
  have ht := (sq_pos_of_pos hR).ne'
  simp only [signedLong,quad,boundedLeg,shortLeg,div_mul_eq_mul_div,← sum_div,div_pow,
    mul_sub,mul_div_cancel₀ _ ht,mul_left_comm (R^2) (2:ℝ)]

theorem genuine_quad (hv : 0 ≤ v) (hg : 0 ≤ g) (hh : mass v g h ≠ 0) (R : ℝ) (i : Axis) :
    (L:ℝ)^2 * energy i h ≤ 2 * quad h.1 (shortLeg R i h.2.1 h.1) +
      2 * (∑ j, |remainder R i h j|)^2 := by
  have ht : (∑ C ∈ cycles h.1, (∑ j ∈ C, |remainder R i h j|)^2) ≤
      (∑ j, |remainder R i h j|)^2 := by
    refine (sum_sq_le_sq_sum_of_nonneg fun _ _ => by positivity).trans_eq ?_
    exact congrArg (fun a : ℝ => a^2) (Mott.Wind.sum_cycles h.1 _)
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left ht zero_le_two))
  rw [energy,quad,mul_sum,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun U hu => ?_
  rw [← mul_pow,← sum_leg_lift hv hg hh i hu]
  have he := pow_le_pow_left₀ (abs_nonneg _) (abs_sum_le_sum_abs (remainder R i h) U) 2
  rw [sq_abs] at he
  unfold remainder at he ⊢
  rw [sum_sub_distrib] at he
  nlinarith only [he,sq_nonneg ((∑ j ∈ U, leg h.2.2 i j) -
    2 * (∑ j ∈ U, shortLeg R i h.2.1 h.1 j))]

theorem leg_error_bound (hv : 0 ≤ v) (hg : 0 ≤ g) (hh : mass v g h ≠ 0)
    (hR : 0 < R) (hL : 2 * R < L) (hm : 2 * R * (m:ℝ) ≤ L) (i : Axis) :
    (L:ℝ)^2 * energy i h ≤
      (2 * (L:ℝ)^2) * (W h.2.2 i : ℝ)^2 +
      (40 * ((L^3:ℕ):ℝ) * Real.exp (-R)) * legBill h -
      (R^2 * ((L^3:ℕ):ℝ)^2) * Mott.Marks.signedBias (boundedLeg R i) m h.2.1 h.1 := by
  have hl : 0 < L := Nat.cast_pos.mp (by linarith : (0:ℝ) < L)
  rw [measure_step hR hl]
  have hp := pow_le_pow_left₀ (abs_nonneg _) (separate_all hv hg hh i hR.le hm) 2
  rw [sq_abs] at hp
  nlinarith only [hp,genuine_quad hv hg hh R i,remainder_sum hv hg hh hR.le hL i,
    sq_nonneg (2*((L:ℝ)*(W h.2.2 i:ℝ)) - signedLong m h.1 (shortLeg R i h.2.1 h.1))]

end Kernel
end Sweep
