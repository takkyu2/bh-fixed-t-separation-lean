module

public import Sweep.SpanRead

/-! # Scales for communication tests and counts in balls -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Scene
set_option synthInstance.maxSize 512


open Wind Wind.Resolvent Wind.Full Spatial Sweep.Chain Sweep.FilmEnergy
variable {L M m a C j k p b t D : ℕ} {w : ℝ}

set_option exponentiation.threshold 250000000000



open Patch
namespace Wide

theorem reduce_power (h : Wide a C m w D t) (he : p ≤ D) : Wide a C m w p t := by
  refine ⟨h.base,h.first,h.steps,h.cost,h.film,?_⟩
  intro L hL
  have hn : 1 ≤ Nat.log 2 L := Nat.le_log_of_pow_le (by decide) ((show 2 ≤ t by
    have := h.base; omega).trans hL)
  exact (Nat.pow_le_pow_right (Nat.one_le_pow a _ hn) he).trans (h.small _ hL)

theorem span_width (ht : 5 ≤ t) (hj : j ≤ t) : width (j+1) ≤ t^3 := by
  apply Bands.close_width (n:=2) ht
  exact Bands.close_sum (by omega) (by simpa using hj) (by simp; omega)

theorem span_room (ht : 5 ≤ t) (hj : j ≤ t) (hL : t^5000000 ≤ L) :
    width (j+1) ≤ L :=
  (span_width ht hj).trans ((Nat.pow_le_pow_right (by omega : 1 ≤ t)
    (by decide : 3 ≤ 5000000)).trans hL)

theorem read_room (ht : 5 ≤ t) (hj : j ≤ t) : j+1+t^8000+5 ≤ t^(2*6006) := by
  have hp : 1 ≤ t := by omega
  have h₁ : j+1 ≤ t^8000 := by
    have h₂ := Nat.pow_le_pow_right hp (by decide : 2 ≤ 8000)
    exact le_trans (by nlinarith) h₂
  have h₂ := ht.trans (Nat.le_self_pow (by decide : 8001 ≠ 0) t)
  exact (Bands.close_sum (by omega) (Bands.close_sum (by omega) h₁ le_rfl)
    h₂).trans (Nat.pow_le_pow_right hp (by decide))

theorem cut_room (ht : 1 ≤ t) (hL : t^5000000 ≤ L) : t^1000 ≤ marks L := by
  apply below_marks
  rw [← pow_mul]
  exact (Nat.pow_le_pow_right ht (by decide : 1000*2400 ≤ 5000000)).trans hL

theorem from_room (ht : 1 ≤ t) (hL : t^5000000 ≤ L) : (t:ℝ)^970 ≤ L :=
  Nat.cast_pow t 970 (α:=ℝ) |>.symm.trans_le
    (Nat.cast_le.mpr ((Nat.pow_le_pow_right ht (by decide : 970 ≤ 5000000)).trans hL))

theorem glitch_budget (ht : 5 ≤ t) (hj : j ≤ t) :
    (width (j+1):ℝ)^3 * (1/(t:ℝ)^970 + 2/(t:ℝ)^970) ≤ 3/(t:ℝ)^950 := by
  have h₀ : 1 ≤ t := by omega
  have h₁ : (1:ℝ) ≤ t := Nat.one_le_cast.mpr h₀
  have h₂ : (width (j+1):ℝ)^3 ≤ (t:ℝ)^20 := by
    exact_mod_cast (Nat.pow_le_pow_left (span_width ht hj) 3).trans
      (by rw [← pow_mul]; exact Nat.pow_le_pow_right h₀ (by decide) : (t^3)^3 ≤ t^20)
  refine (mul_le_mul_of_nonneg_right h₂ (by positivity)).trans_eq ?_
  rw [← add_div,show 970 = 20+950 by decide,pow_add,← div_div,← mul_div_assoc,
    mul_div_cancel₀ _ (by positivity : (t:ℝ)^20 ≠ 0)]
  norm_num
end Wide

end Mott.Scene
