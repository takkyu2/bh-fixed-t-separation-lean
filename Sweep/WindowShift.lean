module

public import Sweep.WindowUnits

/-! # Converting volume factors into the error budget and the gain in mark count -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Wind.Resolvent
set_option synthInstance.maxSize 512


namespace Window

variable {h V X x y : ℝ} {i j k a b c : ℤ}


namespace Units
variable {u : Units h V X}

theorem Size.toBudget (hx : u.Size x i 1 0) : u.Size x i 0 1 := by
  refine ⟨hx.1,hx.2.trans ?_⟩
  simp only [zpow_zero,zpow_one,mul_one]
  have := u.pos
  exact mul_le_mul_of_nonneg_left u.cost (by positivity)

theorem Size.shift (hx : u.Size x i j 0) (hb : h^2400 ≤ V) :
    u.Size x (i-2400) (j+1) 0 := by
  refine ⟨hx.1,hx.2.trans ?_⟩
  have hh := u.pos
  have hv := u.volume
  rw [zpow_sub₀ hh.ne',zpow_add₀ hv.ne',zpow_one,zpow_zero,mul_one,mul_one,
    show h^(2400:ℤ) = h^(2400:ℕ) by norm_cast]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ V^j)) (by positivity : 0 ≤ h^i / h^2400))
  exact le_of_eq (by field_simp)

theorem Size.within (hx : u.Size x i 0 1) (hi : i ≤ -1) : x ≤ X / h := by
  have hh := (hx.weaken hi).2
  simpa only [_root_.zpow_neg_one,zpow_zero,zpow_one,mul_one,inv_mul_eq_div] using hh

theorem Size.shrink (hx : u.Size x i 0 0) (hi : i ≤ 0) : x ≤ 1 := by
  simpa using (hx.weaken hi).2

theorem Size.fit (hx : u.Size x i 1 0) (hi : i ≤ 0) : x ≤ V := by
  simpa using (hx.weaken hi).2

theorem Size.ratio (hx : u.Size x i 1 0) {m : ℕ} (hi : i ≤ -(m:ℤ)) :
    x ≤ (h⁻¹)^m * V := by
  simpa only [_root_.zpow_neg,zpow_natCast,zpow_one,zpow_zero,mul_one,inv_pow] using (hx.weaken hi).2

theorem Size.mono (hx : u.Size x i j k) {a : ℤ} (hxy : 0 ≤ y) (hy : y ≤ x)
    (hi : i ≤ a) : u.Size y a j k :=
  (hx.weaken hi).bound hxy hy

theorem Size.squareInv (hx : u.Size x⁻¹ i j k) :
    u.Size (x^2)⁻¹ (i*2) (j*2) (k*2) := by rw [← inv_pow]; exact hx.power 2

end Units

end Window

end Mott.Wind.Resolvent
