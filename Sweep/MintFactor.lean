module

public import Sweep.MintMass

/-! # Separating the length and winding variables on the same marked sample -/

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

set_option exponentiation.threshold 2500000

open Patch Spatial.Bands Weighted
variable {p C j l b : ℕ} [NeZero b] {i : Axis} {u v : Site L}
  {v₀ g z δ : ℝ} {t : ℝ} {e : ℕ}
open Sweep.Grains


def tiltMoment (n : ℕ) (i : Axis) (e : ℕ) :=
  (P.law n).eval (gain i e) / (L:ℝ)^3

def amplitude (t : ℝ) (e : ℕ) := 2*(t^e*Lace.excess e)

theorem amplitude_bounds (ht : t ∈ Set.Icc (0:ℝ) 1) (e : ℕ) :
    amplitude t e ∈ Set.Icc (0:ℝ) 2 := by
  have hh := Lace.excess_unit e
  exact ⟨mul_nonneg zero_le_two (mul_nonneg (pow_nonneg ht.1 _) hh.1),
    mul_le_of_le_one_right zero_le_two ((mul_le_of_le_one_left hh.1
      (pow_le_one₀ ht.1 ht.2)).trans hh.2)⟩

theorem independent (ht : t ∈ Set.Icc (0:ℝ) 1) (i : Axis) (e : ℕ) :
    |P.tiltMoment n i e - amplitude t e * P.tiltMoment n i 0| ≤
      amount e * P.whole (n:=n) (premium t) i := by
  have he : (P.law n).eval (gain i 0) = (P.law n).eval (arcScore i)/2 := by
    rw [← eval_div]
    exact eval_congr _ fun _ _ => gain_zero i _
  have ha := paid_premium P.hr P.hw P.hi.fits.small P.hi.fits.upper cal P.two P.side P.capacity
    (n:=n) i t
  have hm := (P.law n).eval_mono fun x _ => gain_error ht i e x
  rw [eval_mul] at hm
  rw [tiltMoment,tiltMoment,he,← mul_div_assoc,amplitude,show
    2*(t^e*Lace.excess e) * ((P.law n).eval (arcScore i)/2) =
    (t^e*Lace.excess e) * (P.law n).eval (arcScore i) by ring,← sub_div,← eval_mul,← eval_sub,
    abs_div,abs_of_nonneg (by positivity : 0 ≤ (L:ℝ)^3),whole,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (((P.law n).abs_eval _).trans (hm.trans
    (mul_le_mul_of_nonneg_left ha (amount_nn _)))) (by positivity)

def alignedMoment (v₀ g t : ℝ) (i : Axis) (e n : ℕ) (δ : ℝ) :=
  (P.law n).eval (premium t) ≤ δ ∧ |P.tiltMoment n i e - Sweep.Grains.moment v₀ g e i L/L| ≤ δ

theorem normalized (ht : t ∈ Set.Icc (0:ℝ) 1)
    (h₀ : P.alignedMoment v₀ g t i 0 n δ) (he : P.alignedMoment v₀ g t i e n δ) :
    |Sweep.Grains.moment v₀ g e i L/L - amplitude t e * (Sweep.I v₀ g i L/L)| ≤
      3*δ + amount e * P.whole (n:=n) (premium t) i := by
  have hm : Sweep.Grains.moment v₀ g 0 i L = Sweep.I v₀ g i L := by simp only [Sweep.Grains.moment,Sweep.Grains.test,pow_zero,one_mul,Sweep.I]
  have hw := h₀.2
  rw [hm] at hw
  have hc := abs_le.mp he.2
  have hx := abs_le.mp (P.independent (n:=n) ht i e)
  have hh := (mul_le_mul (amplitude_bounds ht e).2 hw (abs_nonneg _) zero_le_two)
  rw [← abs_of_nonneg (amplitude_bounds ht e).1,← abs_mul,mul_sub,abs_le] at hh
  rw [abs_le]
  constructor <;> linarith only [hc.1,hc.2,hx.1,hx.2,hh.1,hh.2]

end Mott.Scene.Trial
