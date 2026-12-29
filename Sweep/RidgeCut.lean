module

public import Sweep.RidgeYoung

/-! # A local change of gauge in a closed walk with a distinguished vertex -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Sweep.Chain
set_option synthInstance.maxSize 512

variable {X : Type} [Fintype X] {K A : Matrix X X ℝ}
  {x y : X} {u v : X → ℝ} {n m j : ℕ}

variable {L Q : ℕ} [NeZero L] {s : X → Site L} {b : Site L → X}

open Current
open Mott (separation sep_triangle sep_symm sep_self ringSep ringSep_triangle)
variable {R D t l r : ℕ} {i : Axis} {q : X → ℝ} {v₀ : Site L → ℝ}

variable [DecidableEq X]

variable {z : X} {c e : ℝ}

def originGauge (s : X → Site L) (i : Axis) (f : Site L → ℝ) (R : ℕ) (y x : X) :=
  if 16*R ≤ L then f (s y) * height s i y x else 0

def residual (K : Matrix X X ℝ) (q : X → ℝ) (s : X → Site L) (i : Axis)
    (f : Site L → ℝ) (R n : ℕ) (y x z : X) :=
  f (s x) * first K q n x z -
    (originGauge s i f R y z - originGauge s i f R y x) * (slow K ^ n) x z

theorem Lift.adjust (hf : Lift K q (location s i) L) (hk : Markov K)
    (hs : UnitRange K s) (f : Site L → ℝ) (hr : 16*R ≤ L)
    (hh : 8*(separation (s x) (s y)+n) ≤ L) (x' : X) :
    residual K q s i f R n y x x' =
      (f (s x)-f (s y)) * first K q n x x' := by
  simp only [residual,originGauge,ite_eq_left hr,← mul_sub,sub_mul]
  rcases (hk.slow_markov.pow n).1 x x' |>.eq_or_lt with he|he
  · have ht := hf.first_bound hk n x x'
    rw [← he,mul_zero] at ht ⊢
    rw [abs_nonpos_iff.mp ht]
    ring
  have hu : separation (s y) (s x) = separation (s x) (s y) := sep_symm _ _
  have hp : separation (s y) (s x') ≤ separation (s y) (s x) + separation (s x) (s x') :=
    sep_triangle _ _ _
  have hv := hs.lazy.power hk.slow_markov he
  have hl := NeZero.pos L
  rw [hf.local_first (y := y) hk hs (by omega) (by omega) (by omega)]
  ring

theorem Lift.uncut (hf : Lift K q (location s i) L) (hk : Markov K)
    (hs : UnitRange K s) (f : Site L → ℝ) (R n : ℕ) (y x z : X) :
    |residual K q s i f R n y x z| ≤ (|f (s x)| + |f (s y)|) * (n * (slow K ^ n) x z) := by
  have ht := (hk.slow_markov.pow n).1 x z
  refine (abs_sub _ _).trans ?_
  rw [add_mul,abs_mul,abs_mul,abs_of_nonneg ht]
  refine add_le_add (mul_le_mul_of_nonneg_left (hf.first_bound hk _ _ _) (abs_nonneg _)) ?_
  by_cases hu : 16*R ≤ L
  · simp only [originGauge,ite_eq_left hu,← mul_sub,abs_mul]
    rw [mul_assoc]
    rcases ht.eq_or_lt with hh|hh
    · simp only [← hh,mul_zero,le_refl]
    have hh' := (height_dist s i y x z).trans (Nat.cast_le.mpr (hs.lazy.power hk.slow_markov hh))
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hh' ht) (abs_nonneg _)
  simp only [originGauge,ite_eq_right hu,sub_zero,abs_zero,zero_mul]
  positivity

end Sweep.Chain
