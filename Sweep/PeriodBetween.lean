module

public import Sweep.PeriodWidth

/-! # Transfer of short intervals in the cycle length distribution -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Scene.Trial
set_option synthInstance.maxSize 512


open Wind Wind.Resolvent Wind.Full Spatial Sweep.Chain Sweep.FilmEnergy
variable {τ : Type} {L M K n m d a : ℕ} [NeZero K] [NeZero L] [NeZero M]
  [Fintype τ] [DecidableEq τ] {s r w : ℝ} {cal : Calendar τ m d}

variable (P : Trial cal s r w a L K)

set_option exponentiation.threshold 5000000

open Patch
variable {p j k R C : ℕ}

variable (h : Wide a C m w 5000000 j)


theorem middle (hpaid : P.paid n) (hj : P.A.t ≤ j) (hu : (j+1)^1000 ≤ marks L) :
    (P.root n).event (interval j) ≤ 4/(j:ℝ)^979 := by
  have h₁ := P.direct hpaid hj ((Nat.pow_le_pow_left (Nat.le_succ _) _).trans hu)
  have h₂ := P.direct hpaid (hj.trans (Nat.le_succ _)) hu
  have hp := P.hi.pos.trans_le hj
  refine ((P.root n).event_mono ?_).trans (((P.root n).event_or _ _).trans
    ((add_le_add h₁ h₂).trans ?_))
  · rintro x _ ⟨z,hz,ha,hb⟩
    by_cases ht : z ∈ active x.2
    · exact .inr ⟨z,hz,fun he => hb (he.mp ht)⟩
    exact .inl ⟨z,hz,fun he => ht (he.mpr ha)⟩
  have ht : 2/((j+1:ℕ):ℝ)^979 ≤ 2/(j:ℝ)^979 :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr (Nat.le_succ _)) _)
  refine (add_le_add le_rfl ht).trans_eq ?_
  rw [← add_div]
  norm_num

include h in
omit [NeZero K] [NeZero L] [Fintype τ] [DecidableEq τ] in
theorem short_side (hj : j ≤ P.A.t) : j^5000000 ≤ L :=
  h.available (hj.trans (by simpa using P.hi.room_for (i:=1) (by decide))) (hj.trans P.level)

include h in
theorem band (ha : P.access C n) (hj : j ≤ P.A.t) :
    (P.root n).event (interval j) ≤ 12/(j:ℝ)^979 := by
  have h₁ : Decided ((j+1)^8000+5) (K := K) (τ := τ) (n := n) (m := m) (d := d)
      (fun _ _ x => interval j x) := interval_decided (τ := τ) (K := K) (n := n) (m := m) (d := d)
    (le_refl ((j+1)^8000+5))
  refine (P.transfer_aux ha h₁ h (P.short_side h hj) (by decide : 0 < 4) (by decide)
    h.reading (b := 4/(j:ℝ)^979) (fun T ht h₀ => T.middle ht h₀ h.more_marks)).trans ?_
  have hp := h.cast_pos
  have h₂ : 8/(j:ℝ)^(4*1000) ≤ 8/(j:ℝ)^979 :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_right₀ h.cast_one (by decide))
  refine (add_le_add le_rfl h₂).trans_eq ?_
  rw [← add_div]
  norm_num

end Mott.Scene.Trial
