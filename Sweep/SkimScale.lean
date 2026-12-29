module

public import Sweep.EscortCurrent

/-! # A small discount and two first moments paid for by the trial stress -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Scene.Trial
set_option synthInstance.maxSize 512


open Wind Wind.Resolvent Wind.Full Spatial Sweep.Chain Sweep.FilmEnergy
variable {τ : Type} {L M K n m d a : ℕ} [NeZero K] [NeZero L] [NeZero M]
  [Fintype τ] [DecidableEq τ] {s r w : ℝ} {cal : Calendar τ m d}


open Patch Weighted
set_option exponentiation.threshold 250000000000
variable (P : Trial cal s r w a L K) {Q : Trial cal s r w a M K}
  {R j k t b l : ℕ} {i : Axis} {hl : width R ≤ L} {hm : width R ≤ M}
  {x : Root τ L K n m d} {y : Root τ M K n m d} {u v : Site L}

variable {c ε z : ℝ} {U : P.Potential n}


omit [Fintype τ] [NeZero K] [NeZero L] [DecidableEq τ] in
include P in
theorem discount : P.A.r * (L:ℝ)^2 ≤ 1 := by
  have he := P.hi.mass
  have hd : (marks L:ℝ) ≤ L := (le_self_pow₀ he.one (by decide : 2400 ≠ 0)).trans he.space
  rw [P.hi.density,Window.coarse,div_mul_eq_mul_div,div_le_one he.volume]
  rw [pow_succ (L:ℝ) 2,mul_comm ((L:ℝ)^2)]
  exact mul_le_mul_of_nonneg_right hd (by positivity)

omit [Fintype τ] [NeZero K] [NeZero L] [DecidableEq τ] in
theorem discount_point (z : ℝ) : |P.A.r*z| * L ≤ P.A.r * z^2 + 1 := by
  have hr := P.hi.fits.small
  rw [abs_mul,abs_of_pos hr]
  have he := mul_nonneg hr.le (sq_nonneg (|z|-(L:ℝ)))
  rw [sub_sq,sq_abs] at he
  linarith only [he,P.discount,mul_nonneg hr.le (sq_nonneg z)]

theorem count_small (U : P.Potential n) (x : Root τ L K n m d) :
    (P.load x:ℝ) ≤ P.stress U x := by
  rcases le_total (P.load x:ℝ) 1 with ht|ht
  · exact ht.trans (P.stress_one U x)
  exact (le_self_pow₀ ht (by decide : 8 ≠ 0)).trans (P.count_stress U x)

theorem radius_small (U : P.Potential n) (x : Root τ L K n m d) :
    (P.radius x:ℝ) ≤ P.stress U x := by
  rcases le_total (P.radius x:ℝ) 1 with ht|ht
  · exact ht.trans (P.stress_one U x)
  have hw : (P.radius x:ℝ) ≤ P.weight x :=
    (le_self_pow₀ ht (by decide : 9 ≠ 0)).trans (le_mul_of_one_le_left
      (by positivity : 0 ≤ (P.radius x:ℝ)^9) (by norm_num : (1:ℝ) ≤ 686))
  refine hw.trans ((le_self_pow₀ (ht.trans hw) (by decide : 4 ≠ 0)).trans ?_)
  unfold stress
  linarith only [P.budgetAt_nn U x,show 0 ≤ (P.load x:ℝ)^8 by positivity]

end Mott.Scene.Trial
