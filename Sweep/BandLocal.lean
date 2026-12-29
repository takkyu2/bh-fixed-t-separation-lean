module

public import Sweep.BandSum

/-! # Charging each offset to a bounded local observation -/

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


def lengthAt (A : Bands) (b : LocalTerm) := b.radius A.m A.k

omit [Fintype τ] [DecidableEq τ] [NeZero L] in
theorem reaches (A : Bands) (b : LocalTerm) : A.lengthAt b ≤ A.reach := by
  cases b <;> simp only [lengthAt,LocalTerm.radius,reach] <;> omega

include h in
omit [NeZero L] in
theorem length_le (b : LocalTerm) : width (A.lengthAt b) ≤ L := by
  have := reaches A b
  have := h.reach_le
  unfold width at *
  omega

def readPower (hk : 2 ≤ K) (cal : Calendar τ m d) (b : LocalTerm)
    (i : Axis) (o : Site L) (P : FilmBag L K n m) :=
  if e : ∃ x, pointAt h.size 0 x = o then
    recordPower h.size hk cal (meter τ d A.Q A.m A.k A.long A.r b i e.choose)
      (2*A.cap) A.cap A.R P
  else 0

theorem readPower_nn (hk : 2 ≤ K) (cal : Calendar τ m d) (b : LocalTerm)
    (i : Axis) (o : Site L) (P : FilmBag L K n m) :
    0 ≤ readPower h hk cal b i o P := by
  unfold readPower
  split
  · exact Weighted.eval_nonneg _ fun _ _ => band_nonnegative _ _
  exact le_rfl

variable [NeZero p] (B : Book τ L K n m p d)

theorem readPower_book (hs : Crowded B.floorSite A.Q) (b : LocalTerm) (i : Axis)
    (ho : o ∈ ball (0:Site L) (A.lengthAt b)) :
    (spool B.slots B.z).eval (fun π => b.meanBand (smallCircuit B (B.straight π))
      B.floorSite B.floorStep A.m A.k A.long A.r A.R i o) =
    readPower h B.two B.cal b i o B.bag := by
  have hh : separation 0 o ≤ A.radius := (mem_ball.mp ho).trans
    ((reaches A b).trans (by unfold radius; omega))
  have he := point_onto h.size hh
  rw [readPower,dite_eq_left he,recordPower,B.band_roll]
  refine Weighted.eval_congr _ fun ξ _ => congrArg (bandPower A.R) (funext fun x => ?_)
  have h₁ := meter_field (m₀ := A.m) (k := A.k) (j := A.long) (le_refl A.radius)
    B h.size hs h.small h.upper b i he.choose ξ x
  rw [he.choose_spec] at h₁
  exact h₁.symm

end Bands

end Mott.Spatial
