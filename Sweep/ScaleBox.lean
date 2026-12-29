module

public import Sweep.ScaleDensity

/-! # A positive volume fraction divided by a polynomial in the auxiliary scale -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Wind.Scale
set_option synthInstance.maxSize 512


open Atlas Atlas.Stack Mott.Patch Wind.Resolvent Sweep.Chain
open Schedule (Moderate)
variable {e z u g H L m N M κ : ℕ} {ℓ : Layout H}
set_option exponentiation.threshold 4096

namespace Parameters
variable (p : Parameters)

variable {Λ : Layout p.H} (hc : Climb Λ p.g u z L)
include hc

theorem cover_bound (hb : Λ.b = p.b) :
    L ≤ p.cover z * Λ.b^(Λ.d-Λ.n) := by
  refine hc.wide.trans_eq ?_
  rw [Layout.sideAt,cover,show p.core z = Λ.b^Λ.n from hc.reserve.symm,← hb,
    mul_assoc _ (Λ.b^Λ.n),← pow_add,Nat.add_sub_of_le Λ.height]
  simp only [mul_assoc]

theorem room_enough (hb : Λ.b = p.b) (hs : p.divisor z ≤ L) :
    roomy Λ (p.κ+1) p.M (week (p.κ+1) p.N p.M * p.short z L) := by
  have hf : 0 < p.short z L :=
    Nat.div_pos (hs.trans (Nat.le_self_pow (by decide : 3 ≠ 0) _)) (Nat.succ_pos _)
  have hr := Nat.pow_le_pow_left (p.cover_bound hc hb) 3
  rw [mul_pow] at hr
  have he : boxCost Λ (p.κ+1) p.M = p.blockCost z := by
    rw [boxCost,hc.reserve]; rfl
  unfold roomy
  rw [he]
  refine Nat.lt_of_mul_lt_mul_left (a := (p.cover z)^3) ?_
  calc
    _ = (p.divisor z - 1) * p.short z L := by rw [divisor,Nat.add_sub_cancel]; ring
    _ < p.divisor z * p.short z L :=
      Nat.mul_lt_mul_of_pos_right (Nat.sub_lt (Nat.succ_pos _) (by decide)) hf
    _ ≤ L^3 := Nat.mul_div_le _ _
    _ ≤ _ := hr

theorem reach_eq : Book.rangeIn Λ p.κ p.N p.M = p.reach z := by
  rw [Book.rangeIn,inRadius,hc.reserve]; rfl

theorem radius_eq (e : ℕ) : Book.outerAt Λ p.κ p.N p.M (e*u) = p.radiusAt e z := by
  rw [Book.outerAt,hc.power,inRadius,hc.reserve]; rfl

theorem cost_eq (e : ℕ) :
    Book.comparisonCost Λ p.κ p.N p.M (e*u) (p.density z) = p.comparison e z := by
  rw [Book.comparisonCost,p.radius_eq hc]; rfl

theorem above (hb : Λ.b = p.b) (hs : 6*p.b*p.H*z^e ≤ L) : e*u ≤ Λ.d := by
  have h : 0 < 6*Λ.b*p.H := by have := Λ.base_pos; have := Λ.width; positivity
  apply (Nat.pow_le_pow_iff_right hc.radix.base).mp
  apply Nat.le_of_mul_le_mul_left _ h
  rw [hc.power]
  rw [← hb] at hs
  exact hs.trans (hc.wide.trans_eq (by simp only [Layout.sideAt,mul_assoc]))

end Parameters

end Mott.Wind.Scale
