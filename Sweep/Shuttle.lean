module

public import Sweep.SkimMean

/-! # Anchored slot values read on the template of the first box -/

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
variable {P : Trial cal s r w a L K} {Q : Trial cal s r w a M K}
  {R j k t b l : ℕ} {i : Axis} {hl : width R ≤ L} {hm : width R ≤ M}
  {x : Root τ L K n m d} {y : Root τ M K n m d} {u v : Site L}


def bring (P : Trial cal s r w a L K) (Q : Trial cal s r w a M K)
    (hl : width R ≤ L) (hm : width R ≤ M) (j t : ℕ)
    (x : Root τ L K n m d) (i : Axis) (y : Root τ M K n m d) :=
  replay (P.alongside Q hl hm j t x y)
    (fun w => Q.answer n i y.2 w - Q.baseValue (Q.answer n i) y)

def rise (P : Trial cal s r w a L K) (n : ℕ) (i : Axis) :=
  P.originShift (P.answer n i)

def tiltAt (P : Trial cal s r w a L K) (n : ℕ) (i : Axis) :=
  P.incline (P.answer n i)

theorem near_tilt (P : Trial cal s r w a L K) (hx : P.regular x.2)
    {z : P.bulk x.2} (hz : nearest (P.site x.2) (x.1+u) z) (i : Axis) :
    |P.answer n i x.2 z - P.baseValue (P.answer n i) (slid u x)| ≤ P.tiltAt n i (slid u x) := by
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs,sub_sq_comm,slid,budgetAt,ite_eq_left hx]
  refine P.base_read _ hx _ _ _ fun y hy => ?_
  exact (P.charts _ hx _).swing (P.markov _) _ hy (Nat.le_succ_of_le (hz _))

def slotSum (P : Trial cal s r w a L K) (x : Root τ L K n m d)
    (f : ↥(P.bulk x.2) → ℝ) (u : Site L) :=
  collectAt (P.site x.2) f (x.1+u)

def sizeBill (P : Trial cal s r w a L K) (n : ℕ) (i : Axis) (u : Site L)
    (x : Root τ L K n m d) :=
  |(P.load (slid u x):ℝ)| * P.tiltAt n i (slid u x)

def originBill (P : Trial cal s r w a L K) (n : ℕ) (i : Axis) (u : Site L)
    (x : Root τ L K n m d) :=
  P.sizeBill n i u x + |(P.load (slid u x):ℝ)| * |P.rise n i u x|

end Mott.Scene.Trial
