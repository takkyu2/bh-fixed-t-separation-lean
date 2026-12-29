module

public import Sweep.FilmReset

/-! # An exact change of variables for every function of the compressed switch board -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Scene
set_option synthInstance.maxSize 512

open Wind Wind.Resolvent Wind.Full Spatial
variable {τ : Type} {L K n m d : ℕ} [NeZero K] [NeZero L] [Fintype τ] {r w ρ : ℝ}
  {B : Book τ L K n m (L^3) d} {cal : Calendar τ m d}
  (hr : 0 ≤ r) (hw : 0 ≤ w) (hp : 0 < ρ) (hu : ρ ≤ 1/2)

variable (cal : Calendar τ m d) (hk : 2 ≤ K) (hl : 3 ≤ L) (hs : L^3 ≤ K)
  {s : ℝ} (U : MeshSize s r w m)

variable [DecidableEq τ]
open Spray Sweep.Chain


def realize (a : Scene τ L K n m d) := a.book.rollReel a.seed

def baseline (a : Scene τ L K n m d) := a.book.straight (realize a)
def coins (a : Scene τ L K n m d) := a.book.orient (realize a)
def circuit (a : Scene τ L K n m d) := smallCircuit a.book (baseline a)
def route (a : Scene τ L K n m d) := (circuit a).run (coins a)
def active (a : Scene τ L K n m d) := Wind.Resolvent.mesh (route a) (marks a.pin)

omit [DecidableEq τ] in
theorem aligned (a : Scene τ L K n m d) : a.book.Aligned (baseline a) :=
  a.book.aligned (a.book.roll_follows _)

theorem route_eq (a : Scene τ L K n m d) :
    route a = reduced (dial (realize a)) (activeFilm a.book) := by
  rw [route,circuit,a.book.floor_run,coins,baseline,a.book.undo_straight]

abbrev BoardTest (τ : Type) (L K n m d : ℕ) [NeZero K] [NeZero L] [Fintype τ] :=
  ∀ B : Book τ L K n m (L^3) d, Reel (L^3) n m →
    Toss B.Mark × Toss (activeFilm B) → ℝ

def sample (f : BoardTest τ L K n m d) (a : Scene τ L K n m d) :=
  f a.book (baseline a) (coins a,a.pin)

def onFilm (f : BoardTest τ L K n m d) (B : Book τ L K n m (L^3) d) :=
  (spool B.slots B.z).eval fun π =>
    (blend B.Mark (uniformPins (↥(activeFilm B)) hp hu)).eval (f B (B.straight π))

theorem pins_eval {X I : Type} [Fintype X] [Fintype I] [DecidableEq I]
    (S : Spray X) (f : Toss I × Toss X → ℝ) :
    (blend I S).eval f = (fair I).law.eval fun c => (pinLaw S).eval fun a => f (c,a) :=
  Weighted.paired_eval _ _ _

theorem sample_mean (B : Book τ L K n m (L^3) d) (f : BoardTest τ L K n m d) :
    (drawn hp hu B).eval (sample f) = onFilm hp hu f B := by
  rw [drawn_eval]
  let S := uniformPins (↥(activeFilm B)) hp hu
  let g := fun π c => (pinLaw S).eval fun p => f B π (c,p)
  have hh := B.roll_law (fun π => g (B.straight π) (B.orient π))
  have ht := B.align_pair g
  refine hh.trans (ht.trans ?_)
  unfold onFilm
  refine (spool B.slots B.z).eval_congr fun π _ => ?_
  exact (pins_eval S (f B (B.straight π))).symm

theorem sample_law (f : BoardTest τ L K n m d) :
    (law hr hw hp hu cal hk hl hs n).eval (sample f) =
      (bondLaw L K n m hr hw).eval fun z =>
        if he : canonW (L^3) (cubicRates L r) 0 (w/((n+1:ℕ):ℝ)) z ≠ 0 then
          onFilm hp hu f (registerFilm cal hk hl hs he)
        else 0 := by
  rw [law_eval]
  refine Weighted.eval_congr _ fun z _ => ?_
  split
  · exact sample_mean hp hu _ f
  rfl

end Mott.Scene
