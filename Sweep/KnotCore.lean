module

public import Sweep.KnotCount

/-! # Truncating the renewal energy to the surviving chain -/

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


def keptEnergy (i : Axis) :=
  if P.regular x then kernelEnergy (circuit x) (P.spray x) (P.bulk x) (x.book.floorStep i)
  else 0

def offPrice (x : Scene τ L K n m d) :=
  flag (¬ P.regular x) * (#(activeFilm x.book):ℝ)^4

def surcharge := 4+10*(P.A.m:ℝ)^2

omit [DecidableEq τ] in
theorem reciprocal : 1/P.A.r ≤ (Fintype.card (↥(activeFilm x.book)):ℝ) := by
  rw [P.hi.density,Window.coarse,one_div,inv_div,Fintype.card_coe]
  refine (div_le_self (by positivity) P.hi.mass.one).trans ?_
  exact_mod_cast x.book.floor_min

theorem difference_price (i : Axis) :
    |Scene.energy P.hi.fits.small P.hi.fits.upper i x - P.keptEnergy x i| ≤
      P.surcharge * P.excess x + 5*P.offPrice x := by
  by_cases hx : P.regular x
  · simp only [keptEnergy,excess,hx,↓reduceIte,offPrice,not_true_eq_false,flag_zero not_false,
      zero_mul,mul_zero,add_zero]
    have ht := small_removed (circuit x) (P.spray x) (P.cover x) (built x) (active_eq x)
      (P.homogeneous x) P.hi.fits.small P.hi.fits.upper (embedded x) P.room_short i
    rw [mul_comm _ (4+_)] at ht
    exact ht
  simp only [keptEnergy,excess,hx,↓reduceIte,offPrice,not_false_eq_true,flag_one trivial,
    one_mul,mul_zero,zero_add,sub_zero]
  have ht := bad_energy (circuit x) (P.spray x) (P.cover x) (built x) (active_eq x)
    (P.homogeneous x) P.hi.fits.small P.hi.fits.upper (q:=x.book.floorStep i) (fun z => disp_bound x.book i z) (P.reciprocal x)
  rw [Fintype.card_coe] at ht
  exact ht

end Mott.Scene.Trial
