module

public import Sweep.TileBranch

/-! # The finite rooted laws with one polylogarithmic budget for local comparisons -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Scene
set_option synthInstance.maxSize 512


open Wind Wind.Resolvent Wind.Full Spatial Sweep.Chain Sweep.FilmEnergy
variable {τ : Type} {L M K n m d a : ℕ} {s r w : ℝ} {cal : Calendar τ m d}



structure Trial (cal : Calendar τ m d) (s r w : ℝ) (a L K : ℕ) where
  mesh : MeshSize s r w m
  capacity : L^3 ≤ K
  side : 3 ≤ L
  domain : largeEnough m (((m+1:ℕ):ℝ)*w) (rootVol L)
  A : Bands
  hi : A.Input L (marks L)
  level : A.t ≤ (Nat.log 2 L)^a

namespace Trial
variable (P : Trial cal s r w a L K)

include P
theorem two : 2 ≤ K := by
  have := P.capacity
  have := Nat.pow_le_pow_left P.side 3
  omega

theorem hw : 0 ≤ w := by linarith only [P.mesh.lower]
theorem hr : 0 ≤ r := P.mesh.pos.le
theorem rate : P.A.r = markRate L := P.hi.density

variable [Fintype τ] [NeZero K] [NeZero L]

def law (n : ℕ) :=
  Scene.law P.hr P.hw P.hi.fits.small P.hi.fits.upper cal P.two P.side P.capacity n

def root (n : ℕ) :=
  rooted P.hr P.hw P.hi.fits.small P.hi.fits.upper cal P.two P.side P.capacity n

def paid [DecidableEq τ] (n : ℕ) := (P.law n).eval
  (fun a => a.book.breakdown P.A.Q P.A.m P.A.r) ≤ 1

theorem total (n : ℕ) : (P.law n).total = 1 :=
  law_total P.hr P.hw P.hi.fits.small P.hi.fits.upper cal P.two P.side P.capacity P.mesh n

theorem normal (n : ℕ) : (P.root n).total = 1 :=
  rooted_total P.hr P.hw P.hi.fits.small P.hi.fits.upper cal P.two P.side P.capacity P.mesh n

theorem mean (f : Root τ L K n m d → ℝ) :
    (P.root n).eval f = (P.law n).eval fun a => (∑ u, f (u,a)) / (L:ℝ)^3 := by
  simp only [root,rooted_eval,law,Nat.cast_pow]

end Trial

end Mott.Scene
