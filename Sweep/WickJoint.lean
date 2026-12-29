module

public import Sweep.WickBare

/-! # Dyadic power decay with a spatially shifted path weight -/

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

variable (h : Season a p C m w j) (hp : P.paid n) (hs : P.spectrum p n) (hf : P.family C p n)


def slid (u : Site L) (x : Root τ L K n m d) : Root τ L K n m d := (x.1+u,x.2)

def currentAt (i : Axis) (l : ℕ) (x : Root τ L K n m d) := broad (2^l) (P.current i) x

def pairedPower (J : Root τ L K n m d → ℝ) (u : Site L) :=
  (P.root n).eval (fun x => J x ^ 2 * P.weight (slid u x))

theorem pairedPower_nn (J : Root τ L K n m d → ℝ) (u : Site L) : 0 ≤ P.pairedPower J u :=
  Weighted.eval_nonneg _ fun _ _ => mul_nonneg (sq_nonneg _) (P.weight_nn _)

include h hp hs hf in
theorem joint_power (hl : 2^l ≤ L) (i : Axis) (u : Site L) :
    P.pairedPower (n:=n) (P.currentAt i l) u *
      (((2^l:ℕ):ℝ)^2*(levelGain l:ℝ)^2) ≤ jointCost j := by
  have ha := P.access_of_family hf
  have hw : (P.root n).eval (fun x => P.weight (slid u x)^orderNeeded) ≤
      pathMoment j orderNeeded := (P.shifted (fun x => P.weight x ^ orderNeeded) u).trans_le
    (P.weight_moment ha hp _ h.heavy)
  have hc : (P.root n).eval (fun x => P.currentAt i l x ^ 4) ≤ Weighted.tailCap j 4 10 :=
    (P.broad_four _).trans (P.current_four ha h.base.fourth i)
  have hm : (levelGain l:ℝ) ≤ (horizon j l:ℝ) := Nat.cast_le.mpr (le_max_right _ _)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) hm 2) (sq_nonneg _)) (P.pairedPower_nn _ _)).trans ?_
  unfold pairedPower
  rw [← Weighted.eval_right]
  refine ((P.root n).eval_mono (fun x _ => weighted_width (x:=P.currentAt i l x)
    h.two l (P.weight_nn (slid u x)))).trans ?_
  rw [Weighted.eval_add,Weighted.eval_add,Weighted.eval_right]
  exact add_le_add (P.bare h hp hs hf hl i) (add_le_add hc hw)

def slopeScale (j l : ℕ) : ℝ := Real.sqrt (jointCost j) / (levelGain l:ℝ)

theorem slopeScale_nn (j l : ℕ) : 0 ≤ slopeScale j l := by unfold slopeScale; positivity

include h hp hs hf in
theorem joint (hl : 2^l ≤ L) (i : Axis) (u : Site L) :
    P.pairedPower (n:=n) (P.currentAt i l) u * ((2^l:ℕ):ℝ)^2 ≤ (slopeScale j l)^2 := by
  have he : (0:ℝ) < levelGain l := Nat.cast_pos.mpr (level_pos _)
  rw [slopeScale,div_pow,Real.sq_sqrt (jointCost_nn j),le_div_iff₀ (by positivity),mul_assoc]
  exact P.joint_power h hp hs hf hl i u

end Mott.Scene.Trial
