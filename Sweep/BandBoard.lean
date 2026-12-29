module

public import Sweep.BandReel

/-! # Retained current on a fixed film with a valid routing -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Spatial
set_option synthInstance.maxSize 512

open Wind Wind.Resolvent Sweep.Chain Patch Tags
open Wind.Scale Spray
variable {L a j : ℕ} [NeZero L] {η r R : ℝ}
  {X ι : Type} [Fintype X] [Fintype ι] [DecidableEq ι]
  {s : X → Site L} {g : Axis → X → ℝ} {D : Switches ι X}
namespace Bands
variable {A : Bands} {F : ℕ} {Y : Type}
open Book
variable {τ : Type} [Fintype τ] [DecidableEq τ] {K n m p d : ℕ} [NeZero K]
  {cal : Calendar τ m d} (h : A.Fits L) {b : LocalTerm} {i : Axis} {o : Site L}

variable [NeZero p] (B : Book τ L K n m p d) {π : Reel p n m}
variable {u : Cutoffs}


def bondLow (hp : p ≤ K) (R : ℝ) (z : Film (Site L) K n m) :=
  scan R fun i k e => bondSum hp z i (modeTest k e) ^ 2

omit [NeZero L] in
theorem base_eq (hf : B.chart.Follows π) (c : Toss B.Mark) (R : ℝ) :
    lowBase R B.floorSite B.floorStep ((smallCircuit B π).run c) = bondLow B.slots R B.z := by
  unfold lowBase bondLow
  exact congrArg (scan (L := L) R) (funext fun i => funext fun k => funext fun e =>
    congrArg (· ^ 2) (bond_modes B hf c i k e))

def rate (A : Bands) (u : Cutoffs) := packetRate A.Q u.J A.t A.R
def fixedCost (A : Bands) (u : Cutoffs) (L : ℕ) (Y X : ℝ) :=
  8 * Y + A.rate u * packetPrice L A.Q A.m u X + 1

def board (π : Reel p n m) :=
  retainedLow (smallCircuit B π) (uniformPins _ h.small h.upper) A.R B.floorSite B.floorStep

theorem total_blend (ι : Type) [Fintype ι] [DecidableEq ι] (S : Spray X) :
    (blend ι S).total = 1 := Weighted.paired_total _ (Coins.total _) (Spray.total _)

theorem board_le (hc : Crowded B.floorSite A.Q) (hr : η ≤ A.r)
    (ho : A.Safe B η F) (ha : Adequate u L A.Q A.m F η) (hπ : B.Aligned π) :
    board h B π ≤ A.fixedCost u L (bondLow B.slots A.R B.z) (bondMass B.slots B.z) +
      mix (filmSignal h B π) := by
  let W := blend B.Mark (uniformPins (↥(activeFilm B)) h.small h.upper)
  have hw : W.total = 1 := total_blend _ _
  have hs := B.floor_embedded hπ.follows
  have hc' (c : Toss B.Mark) := bill_plan _ (B.floor_built _) hs hc ha hr h.upper (ho _ hπ)
    h.run h.run_le h.scale h.scale_le c
  simp only [base_eq B hπ.follows,show ∀ c : Toss B.Mark,
    baseMass B.floorSite B.floorStep ((smallCircuit B π).run c) = bondMass B.slots B.z
      from bond_mass B hπ.follows] at hc'
  unfold filmSignal
  rw [mix_eq,Weighted.eval_add]
  have hh := W.eval_lower hw (f := fun z => 8 * bondLow B.slots A.R B.z +
    8 * diffPrice A.R 1 (shiftFields B.floorSite B.floorStep ((smallCircuit B π).run z.1)) +
    W.eval (fun y => localBill (smallCircuit B π) A.r A.R B.floorSite B.floorStep A.m A.t y.1 (marks y.2)) +
    A.rate u * packetPrice L A.Q A.m u (bondMass B.slots B.z) + 1)
    (a := board h B π) (fun z _ => hc' z.1)
  rw [Weighted.eval_add,Weighted.eval_add,Weighted.eval_add,Weighted.eval_add,
    W.const_eval hw,W.const_eval hw,W.const_eval hw,W.const_eval hw] at hh
  refine hh.trans_eq ?_
  unfold fixedCost
  exact show _ = _ from by change _ = _ + (W.eval _ + W.eval _); ring

end Bands

end Mott.Spatial
