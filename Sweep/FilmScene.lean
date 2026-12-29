module

public import Sweep.FilmPick

/-! # The complete finite sample retains the film, spatial routing seeds and independent pins -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott
set_option synthInstance.maxSize 512

open Wind Wind.Resolvent Wind.Full Spatial
variable {τ : Type} {L K n m d : ℕ} [NeZero K] [NeZero L] [Fintype τ] {r w ρ : ℝ}
  {B : Book τ L K n m (L^3) d} {cal : Calendar τ m d}
  (hr : 0 ≤ r) (hw : 0 ≤ w) (hp : 0 < ρ) (hu : ρ ≤ 1/2)


structure ViewSample (X Y : Type) (I : X → Type) where
  book : X
  seed : Y
  pin : Toss (I book)

abbrev Scene (τ : Type) (L K n m d : ℕ) [NeZero K] [NeZero L] [Fintype τ] :=
  ViewSample (Book τ L K n m (L^3) d) (Book.Noise L K n m) (fun B => ↥(activeFilm B))

namespace Scene

def pinLaw {X : Type} [Fintype X] (S : Spray X) := S.law

theorem pin_total {X : Type} [Fintype X] (S : Spray X) : (pinLaw S).total = 1 := S.total

def drawn (B : Book τ L K n m (L^3) d) : Weighted (Scene τ L K n m d) :=
  ((unif (Book.Noise L K n m)).paired
    (pinLaw (uniformPins (↥(activeFilm B)) hp hu))).push (fun x => ⟨B,x.1,x.2⟩)

def atFilm (cal : Calendar τ m d) (hk : 2 ≤ K) (hl : 3 ≤ L) (hs : L^3 ≤ K)
    (z : Film (Site L) K n m) : Weighted (Scene τ L K n m d) :=
  if he : canonW (L^3) (cubicRates L r) 0 (w/((n+1:ℕ):ℝ)) z ≠ 0 then
    drawn hp hu (registerFilm cal hk hl hs he)
  else Weighted.emptyLaw _

def law (cal : Calendar τ m d) (hk : 2 ≤ K) (hl : 3 ≤ L) (hs : L^3 ≤ K) (n : ℕ) :=
  (bondLaw L K n m hr hw).pick (atFilm (r := r) (w := w) hp hu cal hk hl hs)

theorem drawn_eval (B : Book τ L K n m (L^3) d) (f : Scene τ L K n m d → ℝ) :
    (drawn hp hu B).eval f = (unif (Book.Noise L K n m)).eval fun ξ =>
      (pinLaw (uniformPins (↥(activeFilm B)) hp hu)).eval fun a => f ⟨B,ξ,a⟩ := by
  rw [drawn,Weighted.push_eval,Weighted.paired_eval]

theorem drawn_total (B : Book τ L K n m (L^3) d) : (drawn hp hu B).total = 1 := by
  rw [drawn,Weighted.push_total]
  exact Weighted.paired_total _ (unif_total _) (pin_total _)

end Scene

end Mott
