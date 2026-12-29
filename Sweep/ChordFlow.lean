module

public import Sweep.ChordSetup
public import Sweep.WaveResult
public import Sweep.KnotEnvelope

/-! # The surviving chain carries the entire retained zero mode -/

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

variable {i : Axis}


def spray := uniformPins (↥(activeFilm x.book)) P.hi.fits.small P.hi.fits.upper

def drive (i : Axis) := datum (P.bulk x) (x.book.floorStep i)

theorem cover : Covers (circuit x) (P.spray x) := covers_all _ _ _

omit [DecidableEq τ] in
theorem homogeneous : ∀ z, (P.spray x).p z = P.A.r := fun _ => rfl

theorem drive_bound (i : Axis) (z : P.bulk x) : |P.drive x i z| ≤ 1 :=
  disp_bound x.book i z

omit [NeZero L] [Fintype τ] [NeZero K] [DecidableEq τ] in
include P in
theorem room_short : 8*P.A.m+3 ≤ L := by
  have h₁ := P.hi.length
  have h₂ := P.hi.large
  exact le_trans (by nlinarith) (P.hi.room_for (i:=2) (by decide))

theorem net_exact (i : Axis) : net i x = ∑ z, P.drive x i z := by
  unfold drive
  rw [datum_sum]
  exact (short_trace_zero (circuit x) (P.spray x) (P.cover x) (built x) (active_eq x)
    (P.homogeneous x) (embedded x) P.room_short i).2

theorem current_on (hx : P.regular x) (i : Axis) (o : Site L) :
    P.current i (o,x) = ∑ z ∈ univ.filter (fun z => P.site x z = o), P.drive x i z :=
  ite_eq_left hx

theorem current_net (hx : P.regular x) (i : Axis) :
    ∑ o, P.current i (o,x) = net i x := by
  rw [P.net_exact]
  simp_rw [P.current_on x hx i]
  exact sum_fiberwise _ _ _

theorem mode_bound (i : Axis) (o : Site L) :
    (constantMode (P.current i) (o,x))^2 ≤ (net i x / (L:ℝ)^3)^2 := by
  rw [constantMode,unif_eval,site_card,Nat.cast_pow]
  by_cases hx : P.regular x
  · rw [P.current_net x hx i]
  simp only [current,hx,↓reduceIte,sum_const_zero,zero_div,ne_eq,OfNat.ofNat_ne_zero,
    not_false_eq_true,zero_pow]
  exact sq_nonneg _

end Mott.Scene.Trial
