module

public import Sweep.SharePlan

/-! # Tracking powers of the mark count, the volume and the current budget -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Wind.Resolvent
set_option synthInstance.maxSize 512


namespace Window

variable {h V X x y : ℝ} {i j k a b c : ℤ}


structure Units (h V X : ℝ) : Prop where
  large : 4096 ≤ h
  volume : 0 < V
  cost : V ≤ X

namespace Units
variable (u : Units h V X)

def Size (_u : Units h V X) (x : ℝ) (i j k : ℤ) :=
  0 ≤ x ∧ x ≤ h^i * V^j * X^k

include u in
theorem pos : 0 < h := by linarith only [u.large]

include u in
theorem one : 1 ≤ h := by linarith only [u.large]

include u in
theorem current : 0 < X := u.volume.trans_le u.cost

theorem constant (hx : 0 ≤ x) (hy : x ≤ 4096) : u.Size x 1 0 0 :=
  ⟨hx,by simpa using hy.trans u.large⟩

theorem single : u.Size 1 0 0 0 := by simp [Size]

theorem gain : u.Size h 1 0 0 := ⟨u.pos.le,by simp⟩

theorem base : u.Size V 0 1 0 := ⟨u.volume.le,by simp⟩

theorem budget : u.Size X 0 0 1 := ⟨u.current.le,by simp⟩

theorem inverse : u.Size V⁻¹ 0 (-1) 0 := by
  have := u.volume
  exact ⟨by positivity,by simp⟩

theorem reciprocal : u.Size h⁻¹ (-1) 0 0 := by
  have := u.pos
  exact ⟨by positivity,by simp⟩

variable {u}

theorem Size.bound (hx : u.Size x i j k) (hy : 0 ≤ y) (hle : y ≤ x) : u.Size y i j k :=
  ⟨hy,hle.trans hx.2⟩

theorem Size.mul (hx : u.Size x i j k) (hy : u.Size y a b c) : u.Size (x*y) (i+a) (j+b) (k+c) := by
  refine ⟨mul_nonneg hx.1 hy.1,(mul_le_mul hx.2 hy.2 hy.1 (hx.1.trans hx.2)).trans_eq ?_⟩
  rw [zpow_add₀ u.pos.ne',zpow_add₀ u.volume.ne',zpow_add₀ u.current.ne']
  ring

theorem Size.div (hx : u.Size x i j k) (hy : u.Size y⁻¹ a b c) : u.Size (x/y) (i+a) (j+b) (k+c) := by
  rw [div_eq_mul_inv]; exact hx.mul hy

theorem Size.power (hx : u.Size x i j k) (n : ℕ) : u.Size (x^n) (i*n) (j*n) (k*n) := by
  refine ⟨pow_nonneg hx.1 _,(pow_le_pow_left₀ hx.1 hx.2 n).trans_eq ?_⟩
  simp only [_root_.zpow_mul,zpow_natCast,mul_pow]

theorem Size.weaken (hx : u.Size x i j k) (hl : i ≤ a) : u.Size x a j k := by
  have := u.volume
  have := u.current
  exact ⟨hx.1,hx.2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (zpow_le_zpow_right₀ u.one hl) (by positivity)) (by positivity))⟩

theorem Size.add (hx : u.Size x i j k) (hy : u.Size y a j k) : u.Size (x+y) (max i a+1) j k := by
  have hw := u.pos
  have hv := u.volume
  have ht := u.current
  refine ⟨add_nonneg hx.1 hy.1,(add_le_add (hx.weaken (le_max_left i a)).2
    (hy.weaken (le_max_right i a)).2).trans ?_⟩
  rw [← two_mul,zpow_add₀ hw.ne',zpow_one]
  exact (mul_le_mul_of_nonneg_right (show 2 ≤ h by linarith only [u.large])
    (by positivity)).trans_eq (by ring)

end Units

end Window

end Mott.Wind.Resolvent
