module

public import Sweep.BandSignal

/-! # Removing the conditional routing law from the four spectral costs -/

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


def filmSignal (π : Reel p n m) (b : LocalTerm) :=
  signal h (smallCircuit B π) B.floorSite B.floorStep b

def Safe (A : Bands) (B : Book τ L K n m p d) (η : ℝ) (F : ℕ) :=
  ∀ π, B.Aligned π → Bound ((L:ℝ)^12)
    (((L:ℝ)^12)^18 * openingRisk (smallCircuit B π) η B.floorSite A.Q A.m F) 0

theorem filmSignal_le (hc : Crowded B.floorSite A.Q) (hr : η ≤ A.r)
    (ho : A.Safe B η F) (b : LocalTerm) :
    (spool B.slots B.z).eval (fun π => filmSignal h B (B.straight π) b) ≤
      piece h B.two B.cal b B.bag := by
  let V := fun π => A.allowance (smallCircuit B (B.straight π)) B.floorSite B.floorStep b
  let W := spool B.slots B.z
  change W.eval _ ≤ _
  refine le_trans (b := W.eval (fun π => gather (A.lengthAt b) (V π))) ?_ ?_
  · rw [← W.positive_eval,← W.positive_eval (fun π => gather _ _)]
    refine W.positive.eval_mono fun π hπ => ?_
    have ha := B.aligned (B.chart.follows_of_ne (mem_filter.mp hπ).2)
    exact signal_le h (B.floor_built _) (B.floor_embedded ha.follows) hc hr (ho _ ha) b
  rw [gather_eval]
  refine gather_mono fun i o he => le_of_eq ?_
  simp only [V,allowance,Weighted.eval_add,Weighted.eval_mul,Weighted.eval_const,
    W,spool_total,mul_one,readPower_book h B hc b i he]

theorem filmMix_le (hc : Crowded B.floorSite A.Q) (hr : η ≤ A.r)
    (ho : A.Safe B η F) :
    (spool B.slots B.z).eval (fun π => mix (filmSignal h B (B.straight π))) ≤
      subtotal h B.two B.cal B.bag := by
  rw [mix_eval]
  exact mix_mono fun b => filmSignal_le h B hc hr ho b

end Bands

end Mott.Spatial
