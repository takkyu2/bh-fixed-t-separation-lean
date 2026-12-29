module

public import Sweep.DealUse

/-! # Eliminating the auxiliary choice of switch base before applying spatial estimates -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Book
set_option synthInstance.maxSize 512

variable {τ : Type} {L K n m p d : ℕ} [NeZero K]
  (B : Book τ L K n m p d) {π ρ : Reel p n m}
  {s v : Port p n m} {x y : Site L} {t : Stamp n m}

open Wind Wind.Resolvent

open Spatial
variable [NeZero p] [Fintype τ] [DecidableEq τ]


def fieldOn (m₀ k l : ℕ) (r : ℝ) (b : LocalTerm) (i : Axis) (o : Site L) (π : Reel p n m) :=
  b.approx (smallCircuit B π) B.floorSite B.floorStep m₀ k l r (fun _ => false) i o

def rollField (m₀ k l : ℕ) (r : ℝ) (b : LocalTerm) (i : Axis) (o : Site L)
    (ξ : Noise L K n m) :=
  B.fieldOn m₀ k l r b i o (B.rollReel ξ)

theorem fieldOn_eq (hπ : B.chart.Follows π) (m₀ k l : ℕ) (r : ℝ) (b : LocalTerm)
    (i : Axis) (o : Site L) (c : Toss B.Mark) :
    b.approx (smallCircuit B π) B.floorSite B.floorStep m₀ k l r c i o =
      B.fieldOn m₀ k l r b i o (B.contacts.replace c π) := by
  funext x
  exact (B.same_floor hπ (B.contacts.change_follows c hπ) c rfl x o _).approx le_rfl r b i

variable [NeZero L]

theorem band_roll (m₀ k l : ℕ) (r R : ℝ) (b : LocalTerm)
    (i : Axis) (o : Site L) :
    (spool B.slots B.z).eval (fun π => b.meanBand (smallCircuit B (B.straight π))
      B.floorSite B.floorStep m₀ k l r R i o) =
    (unif (Noise L K n m)).eval (fun ξ => bandPower R (B.rollField m₀ k l r b i o ξ)) := by
  refine Eq.trans ?_ ((B.align_law (fun π => bandPower R (B.fieldOn m₀ k l r b i o π))).trans
    (B.roll_law _).symm)
  rw [← Weighted.positive_eval,← Weighted.positive_eval (spool B.slots B.z)
    (fun π => (fair B.Mark).law.eval _)]
  refine Weighted.eval_congr _ fun π hπ => Weighted.eval_congr _ fun c _ => ?_
  exact congrArg (bandPower R)
    (B.fieldOn_eq (B.aligned (B.chart.follows_of_ne (mem_filter.mp hπ).2)).follows m₀ k l r b i o c)

end Mott.Book
