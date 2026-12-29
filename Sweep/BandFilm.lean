module

public import Sweep.BandBoard

/-! # A low-frequency estimate for a film with typical spatial geometry -/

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


def film :=
  (spool B.slots B.z).eval (fun π => board h B (B.straight π))

def primary (u : Cutoffs) :=
  A.fixedCost u L (bondLow B.slots A.R B.z) (bondMass B.slots B.z) +
    subtotal h B.two B.cal B.bag

theorem film_le (hc : Crowded B.floorSite A.Q) (hr : η ≤ A.r)
    (ho : A.Safe B η F) (ha : Adequate u L A.Q A.m F η) :
    film h B ≤ primary h B u := by
  let W := spool B.slots B.z
  unfold primary
  refine le_trans ?_ (add_le_add le_rfl (filmMix_le h B hc hr ho))
  unfold film
  rw [← W.const_eval (spool_total _ _) (A.fixedCost _ _ _ _),← Weighted.eval_add,
    ← Weighted.positive_eval,← Weighted.positive_eval W]
  refine Weighted.eval_mono _ fun π hπ => board_le h B hc hr ho ha ?_
  exact B.aligned (B.chart.follows_of_ne (mem_filter.mp hπ).2)

omit [NeZero K] [NeZero p] in
theorem bondLow_nn (hp : p ≤ K) (R : ℝ) (z : Film (Site L) K n m) :
    0 ≤ bondLow hp R z := by
  have he := scan_mono (R := R) (F := fun _ (_ : Site L) _ => 0)
    (H := fun i k e => bondSum hp z i (modeTest k e) ^ 2) fun _ _ _ => sq_nonneg _
  simpa only [bondLow,show scan R (fun _ (_ : Site L) _ => 0) = 0 by simp [scan]] using he

omit [NeZero p] in
theorem primary_nn (u : Cutoffs) : 0 ≤ primary h B u := by
  refine add_nonneg ?_ (subtotal_nn h _ _ _)
  have h₁ := bondLow_nn B.slots A.R B.z
  have h₂ : 0 ≤ bondMass B.slots B.z := bondLow_nn B.slots 0 B.z
  have h₃ : 0 ≤ A.rate u := packetRate_pos _ _ _ h.scale
  have h₄ := islandPrice_pos A.Q A.m
  have h₅ := spending_pos A.Q u.J A.m u.t L u.R
  unfold fixedCost packetPrice baseBudget
  positivity

end Bands

end Mott.Spatial
