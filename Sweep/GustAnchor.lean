module

public import Sweep.GustLoss

/-! # A uniformly integrable local version of the work density -/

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

set_option exponentiation.threshold 250000000000

variable {d₀ b j C : ℕ} [NeZero b] {i : Axis}
variable {t p D : ℕ}

open Patch
variable {k R : ℕ}


variable {e l : ℕ} {u v : Site L}

variable {x : Scene τ L K n m d}

variable {hd : width R ≤ L} {q : ℕ} {B : ℝ} {f : Spatial.Survey R K n m → ℝ}

open Spatial.Bands

open Weighted
variable {W : Weighted (Spatial.Survey R K n m)} {G : Root τ L K n m d → Prop}
  {hd₁ : width k ≤ L} {hd₂ : width D ≤ L} {F : Root τ L K n m d → ℝ}
  {δ ε : ℝ}

variable (U : P.Potential n) {c z : ℝ}

variable {J : Root τ L K n m d → ℝ} {o : Site L}

variable {A : Root τ L K n m d → ℝ}
  (hf : (P.root n).eval (P.stress U) ≤ c)
  (ha : ∀ y ∈ (P.root n).dom, A y ∈ Set.Icc (0:ℝ) 1)
  (he : (P.root n).eval A ≤ ε) (hz : 0 < z)


def anchored (i : Axis) (u v : Site L) (y : Root τ L K n m d) :=
  P.density i U (slid u y) - P.current i (slid u y) * P.baseValue U (slid v y)

theorem anchored_estimate (i : Axis) (u v : Site L) (y : Root τ L K n m d) :
    |P.anchored U i u v y| ≤ (P.load (slid u y):ℝ) *
      (P.incline U (slid u y) + |P.originShift U u y - P.originShift U v y|) := by
  let a := slid u y
  have he := P.lift_point U i a
  rw [abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (P.load a))] at he
  rw [anchored,mul_add,originShift,originShift,sub_sub_sub_cancel_right]
  refine (abs_sub_le _ (P.current i a * P.baseValue U a) _).trans (add_le_add he ?_)
  change |P.current i a * _ - P.current i a * _| ≤ _
  rw [← mul_sub,abs_mul]
  exact mul_le_mul_of_nonneg_right (P.current_size i a) (abs_nonneg _)

include hf ha he hz in
theorem deleted_anchor (i : Axis) (hj : separation u v ≤ j) :
    (P.root n).eval (fun y => A y * |P.anchored U i u v y|) ≤
      (1+2*j)*deleteRate c z ε := by
  have hc : 0 ≤ c := (eval_nonneg _ fun y _ => P.stress_nn U y).trans hf
  have hε : 0 ≤ ε := (eval_nonneg _ fun y hy => (ha y hy).1).trans he
  have hs := P.deleted_mix U hf ha he hz u
  have hh := P.weighted_change U (deleteRate_nn hc hz hε) hs hj
  refine le_trans ?_ ((add_le_add (hs u) hh).trans_eq (by ring))
  rw [← eval_add]
  refine eval_mono _ fun y hy => ?_
  rw [← mul_add,abs_of_nonneg (mul_nonneg (ha y hy).1 (Nat.cast_nonneg _)),mul_assoc]
  exact mul_le_mul_of_nonneg_left (P.anchored_estimate U i u v y) (ha y hy).1

theorem anchor_eval (i : Axis) (u v : Site L) :
    (P.root n).eval (P.anchored U i u v) =
    P.work i U - P.pair (fun y => P.current i (slid (u-v) y)) (P.baseValue U) := by
  unfold anchored
  rw [eval_sub,P.slide_eval,work,pair,← P.slide_eval (fun y => P.current i (slid (u-v) y) *
    P.baseValue U y) v]
  simp only [slid,add_assoc,add_sub_cancel]

end Mott.Scene.Trial
