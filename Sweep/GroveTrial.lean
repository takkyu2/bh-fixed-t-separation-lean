module

public import Sweep.GroveSum

/-! # Local charts on samples of the single-orbital model -/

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

set_option exponentiation.threshold 5000000

open Patch
variable {p j k R C : ℕ}

variable {u t D : ℕ}

variable (x : Scene τ L K n m d)


def site := Resolvent.place x.book.floorSite (P.bulk x)

def network := live (circuit x) (P.bulk x) (coins x)

def sizeMap (o : Site L) := P.radius (o,x)

def weight (z : Root τ L K n m d) := pathWeight (P.radius z)

theorem built : (circuit x).Built := x.book.floor_built _

theorem embedded : Embedded (circuit x) x.book.floorSite x.book.floorStep :=
  x.book.floor_embedded (aligned x).follows

theorem active_eq : Resolvent.mesh ((circuit x).run (coins x)) (Spray.marks x.pin) = active x := rfl

theorem isolated : Resolvent.Isolated (circuit x) (active x) (P.bulk x) (coins x) :=
  core_isolated _ (active_eq x) _

theorem invariant : Resolvent.mesh ((circuit x).run (coins x)) (P.bulk x) = P.bulk x :=
  mesh_invariant (P.isolated x).2.1

theorem markov : Markov (P.network x) := live_markov (circuit x) (built x) (P.invariant x)

theorem charts (hx : P.regular x) : routes (P.network x) (P.site x) (P.sizeMap x) := by
  intro o
  have hh := P.radius_spec (o,x) hx
  exact spanned.chain hh.2 hh.1 (P.space_for (P.radius_le (o,x))) (built x)
    (P.invariant x) (embedded x)

theorem weight_nn (z : Root τ L K n m d) : 0 ≤ P.weight z := by
  unfold weight pathWeight
  positivity

theorem weight_moment (ha : P.access C n) (hp : P.paid n) (k : ℕ)
    (h : Wide a C m w ((9*k+2)*5000000) j) :
    (P.root n).eval (fun z => P.weight z ^ k) ≤ 686^k * Weighted.tailCap j (9*k) 16 := by
  simp only [weight,pathWeight,mul_pow,← pow_mul,Weighted.eval_mul]
  exact mul_le_mul_of_nonneg_left (P.radius_moment ha hp _ h) (by positivity)

end Mott.Scene.Trial
