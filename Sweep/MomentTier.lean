module

public import Sweep.ScaleTail
public import Sweep.GatherEstimate

/-! # Products and sums with one explicit volume or observable factor -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Wind.Resolvent
set_option synthInstance.maxSize 512


open Mott.Wind.Scale
variable {A W x y Z V U : ℝ} {a b : ℕ}


def Tier (W Z x : ℝ) (a : ℕ) := 0 ≤ x ∧ x ≤ W^a * Z

theorem Tier.base (hx : 0 ≤ x) (hz : x ≤ Z) (W : ℝ) : Tier W Z x 0 :=
  ⟨hx,by simpa using hz⟩

theorem Tier.ofBound (hx : Bound W x a) (hz : 1 ≤ Z) : Tier W Z x a :=
  ⟨hx.1,hx.2.trans (le_mul_of_one_le_right (hx.1.trans hx.2) hz)⟩

theorem Tier.scale (hx : Bound W x a) (hy : Tier W Z y b) : Tier W Z (x*y) (a+b) :=
  ⟨mul_nonneg hx.1 hy.1,by
    rw [pow_add,mul_assoc]; exact mul_le_mul hx.2 hy.2 hy.1 (hx.1.trans hx.2)⟩

theorem Tier.shift (hx : Tier W Z x a) (hy : Bound W y b) : Tier W Z (x*y) (b+a) :=
  mul_comm y x ▸ Tier.scale hy hx

theorem Tier.square (hx : Tier W Z x a) : Tier W (Z^2) (x^2) (a*2) :=
  ⟨sq_nonneg _,by rw [pow_mul,← mul_pow]; exact pow_le_pow_left₀ hx.1 hx.2 _⟩

theorem Tier.weaken (hx : Tier W Z x a) (hw : 1 ≤ W) (hz : 0 ≤ Z) (h : a ≤ b) :
    Tier W Z x b :=
  ⟨hx.1,hx.2.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hw h) hz)⟩

theorem Tier.add (hx : Tier W Z x a) (hy : Tier W Z y b) (hw : 2 ≤ W) (hz : 0 ≤ Z) :
    Tier W Z (x+y) (max a b+1) := by
  have h := one_le_two.trans hw
  refine ⟨add_nonneg hx.1 hy.1,?_⟩
  rw [pow_succ',mul_assoc]
  exact (add_le_add (hx.weaken h hz (le_max_left a b)).2 (hy.weaken h hz (le_max_right a b)).2).trans
    (by rw [← two_mul]; exact mul_le_mul_of_nonneg_right hw (by positivity))

theorem Tier.substitute (hx : Tier W Z x a) (hw : 0 ≤ W) (hz : Z ≤ V) : Tier W V x a :=
  ⟨hx.1,hx.2.trans (mul_le_mul_of_nonneg_left hz (pow_nonneg hw a))⟩

theorem Tier.divide (hx : Tier W Z x a) (hy : Bound W y⁻¹ b) :
    Tier W Z (x/y) (b+a) := by rw [div_eq_mul_inv]; exact hx.shift hy

theorem absorb (ha : 1 ≤ A) (hx : Bound A x a) (hy : Bound A (A^b*y) 0)
    (h : a ≤ b) (hy' : 0 ≤ y) : x*y ≤ 1 :=
  (mul_le_mul_of_nonneg_right (hx.weaken ha h).2 hy').trans (by simpa using hy.2)

end Mott.Wind.Resolvent
