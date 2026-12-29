module

public import Sweep.GustRead

/-! # A weighted first-moment comparison along an arbitrary geodesic -/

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


theorem weighted_change (hc : 0 ≤ c)
    (hJ : ∀ v, (P.root n).eval (fun y => |J y| * P.incline U (slid v y)) ≤ c)
    (hj : separation u v ≤ j) :
    (P.root n).eval (fun y => |J y| * |P.originShift U u y - P.originShift U v y|) ≤
      j*(2*c) := by
  let f := fun (a : Site L) y => J y * P.originShift U a y
  have he (a b : Site L) (h : separation a b ≤ 1) :
      (P.root n).variation f a b ≤ 2*c := by
    rw [two_mul]
    refine le_trans ?_ (add_le_add (hJ a) (hJ b))
    rw [variation,← eval_add]
    refine eval_mono _ fun y _ => ?_
    simp only [f,← mul_sub,abs_mul,originShift,sub_sub_sub_cancel_right,← mul_add]
    exact mul_le_mul_of_nonneg_left (P.edge_incline U y.2
      ((distance_plus a b y.1).trans_le h)) (abs_nonneg _)
  have hh := (P.root n).walking (f:=f) (r:=j) (by positivity : 0 ≤ 2*c)
    (fun a b _ _ => he a b) hj le_rfl
  simpa only [variation,f,← mul_sub,abs_mul] using hh

theorem weighted_shift (hc : 0 ≤ c)
    (hJ : ∀ v, (P.root n).eval (fun y => |J y| * P.incline U (slid v y)) ≤ c)
    (hj : separation 0 u ≤ j) :
    (P.root n).eval (fun y => |J y| * |P.originShift U u y|) ≤ j*(2*c) := by
  have hh := P.weighted_change U hc hJ ((sep_symm _ _).trans_le hj)
  have he (y : Root τ L K n m d) : P.originShift U 0 y = 0 := by
    simp [originShift,slid]
  simpa only [he,sub_zero] using hh

theorem carry (o : Site L) (J : Root τ L K n m d → ℝ) (v : Site L) :
    (P.root n).eval (fun y => |J (slid o y)| * P.incline U (slid v y)) =
    (P.root n).eval (fun y => |J y| * P.incline U (slid (v-o) y)) := by
  rw [← P.slide_eval (fun y => |J y| * P.incline U (slid (v-o) y)) o]
  simp only [slid,add_assoc,add_sub_cancel]

end Mott.Scene.Trial
