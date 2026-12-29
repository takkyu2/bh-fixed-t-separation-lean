module

public import Sweep.SkimScale

/-! # The exact residual when the killing term is removed -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Scene.Trial
set_option synthInstance.maxSize 512


open Wind Wind.Resolvent Wind.Full Spatial Sweep.Chain Sweep.FilmEnergy
variable {τ : Type} {L M K n m d a : ℕ} [NeZero K] [NeZero L] [NeZero M]
  [Fintype τ] [DecidableEq τ] {s r w : ℝ} {cal : Calendar τ m d}


open Patch Weighted
set_option exponentiation.threshold 250000000000
variable (P : Trial cal s r w a L K) {Q : Trial cal s r w a M K}
  {R j k t b l : ℕ} {i : Axis} {hl : width R ≤ L} {hm : width R ≤ M}
  {x : Root τ L K n m d} {y : Root τ M K n m d} {u v : Site L}

variable {c ε z : ℝ} {U : P.Potential n}


def redist (n : ℕ) (i : Axis) : P.Potential n :=
  fun x => (P.network x)ᵀ *ᵥ P.answer n i x

def discountDebt (n : ℕ) (i : Axis) : P.Potential n :=
  fun x z => balanceAt (P.network x) (P.answer n i x) z - P.drive x i z

def unpaid (i : Axis) (x : Root τ L K n m d) :=
  if P.regular x.2 then collectAt (P.site x.2) (fun z => |P.discountDebt n i x.2 z|) x.1 else 0

def sumSquares (i : Axis) (x : Root τ L K n m d) :=
  collectAt (P.site x.2) (fun z => (P.redist n i x.2 z)^2) x.1

theorem discountDebt_eq (i : Axis) (x : Scene τ L K n m d) (hx : P.regular x) (z : P.bulk x) :
    P.discountDebt n i x z = -(P.A.r * P.redist n i x z) := by
  have he := P.equation x i z
  rw [sourceAt,ite_eq_left hx] at he
  unfold discountDebt balanceAt redist
  linarith only [he]

theorem unpaid_nn (i : Axis) (x : Root τ L K n m d) : 0 ≤ P.unpaid i x := by
  unfold unpaid
  split
  · exact sum_nonneg fun _ _ => abs_nonneg _
  exact le_rfl

theorem unpaid_point (i : Axis) (x : Root τ L K n m d) :
    P.unpaid i x * L ≤ P.A.r * P.sumSquares i x + (P.load x:ℝ) := by
  rw [unpaid]
  split
  · rename_i hx
    unfold sumSquares collectAt
    rw [sum_mul,mul_sum]
    have hh := P.recover_count hx x.1
    refine (sum_le_sum (g:=fun z => P.A.r*(P.redist n i x.2 z)^2+1) ?_).trans ?_
    · intro z _
      rw [P.discountDebt_eq i _ hx,abs_neg]
      exact P.discount_point _
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one]
    exact add_le_add le_rfl (Nat.cast_le.mpr hh)
  rw [zero_mul]
  exact add_nonneg (mul_nonneg P.hi.fits.small.le (sum_nonneg fun _ _ => sq_nonneg _))
    (Nat.cast_nonneg _)

end Mott.Scene.Trial
