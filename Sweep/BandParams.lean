module

public import Sweep.ReadNew
public import Sweep.SharePlan

/-! # Finite scales and the cost of replacing independent pins by a length test -/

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

structure Bands where
  Q : ℕ
  m : ℕ
  H : ℕ
  t : ℕ
  N : ℕ
  r : ℝ
  R : ℝ

namespace Bands
variable (A : Bands)

def k := A.t^32-1
def long := Resolvent.room A.Q (A.H^2)
def reach := A.k+A.m+1
def radius := A.reach+A.long+5
def cap := fieldCap A.Q A.k
def fine (L : ℕ) := (2*A.cap)^2 * ((Resolvent.room A.Q A.reach:ℝ) *
  (A.long*A.r + (returnFee L A.Q A.N A.H A.r + 1/(L:ℝ))))

structure Fits (A : Bands) (L : ℕ) : Prop where
  period : A.m ≤ A.H^2
  step : 1 ≤ A.H
  window_le : window A.Q L ≤ 2^A.N
  period_le : width (A.H^2) ≤ L
  small : 0 < A.r
  upper : A.r ≤ 1/2
  size : width A.radius ≤ L
  run : 1 ≤ A.t
  run_le : A.t^32 ≤ L
  scale : 0 < A.R
  scale_le : A.R ≤ L

variable {A} {F : ℕ}

omit [NeZero L] in
theorem Fits.reach_le (h : A.Fits L) : width A.reach ≤ L := by
  have := h.size
  unfold width radius at *
  omega

omit [NeZero L] in
theorem Fits.fine_nn (h : A.Fits L) : 0 ≤ A.fine L := by
  have := h.small
  have := returnFee_nonneg L A.Q A.N A.H h.small.le
  unfold fine
  positivity

theorem fine_bound (hd : η ≤ A.r)
    (ho : Bound ((L:ℝ)^12) (((L:ℝ)^12)^18 * openingRisk D η s A.Q A.m F) 0) :
    relayError D A.r s A.Q A.m F A.N A.H A.k ≤ A.fine L := by
  have hp : 0 < (L:ℝ) := by exact_mod_cast NeZero.pos L
  have hl : (L:ℝ) ≤ ((L:ℝ)^12)^18 := by
    rw [← pow_mul]
    exact le_self_pow₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne L)) (by decide)
  have he : openingRisk D η s A.Q A.m F ≤ 1/(L:ℝ) := by
    rw [le_div_iff₀ hp,mul_comm]
    exact (mul_le_mul_of_nonneg_right hl (openingRisk_nn _ _ _ _ _ _)).trans
      (ho.2.trans_eq (pow_zero _))
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (add_le_add le_rfl ((risk_decreases _ hd _ _ _ _).trans he)))
    (Nat.cast_nonneg _)) (sq_nonneg _)

end Bands

end Mott.Spatial
