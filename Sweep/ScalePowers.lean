module

public import Sweep.ScaleFit

/-! # Accounting for the exceptional configurations by elementary power bounds -/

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

variable {A x y : ℝ} {i j : ℕ}

def Bound (A x : ℝ) (i : ℕ) := 0 ≤ x ∧ x ≤ A^i

theorem Bound.zero (hx : 0 ≤ x) (hy : x ≤ 1) (A : ℝ) : Bound A x 0 := ⟨hx,by simpa using hy⟩
theorem Bound.one (hx : 0 ≤ x) (hy : x ≤ A) : Bound A x 1 := ⟨hx,by simpa using hy⟩

theorem Bound.mul (hx : Bound A x i) (hy : Bound A y j) : Bound A (x*y) (i+j) :=
  ⟨mul_nonneg hx.1 hy.1,by rw [pow_add]; exact mul_le_mul hx.2 hy.2 hy.1 (hx.1.trans hx.2)⟩

theorem Bound.raise (hx : Bound A x i) (k : ℕ) : Bound A (x^k) (i*k) :=
  ⟨pow_nonneg hx.1 _,by rw [pow_mul]; exact pow_le_pow_left₀ hx.1 hx.2 _⟩

theorem Bound.weaken (hx : Bound A x i) (ha : 1 ≤ A) (h : i ≤ j) : Bound A x j :=
  ⟨hx.1,hx.2.trans (pow_le_pow_right₀ ha h)⟩

theorem Bound.add (hx : Bound A x i) (hy : Bound A y j) (ha : 2 ≤ A) :
    Bound A (x+y) (max i j + 1) := by
  have h : 1 ≤ A := by linarith
  refine ⟨add_nonneg hx.1 hy.1,?_⟩
  rw [pow_succ']
  exact (add_le_add (hx.weaken h (le_max_left i j)).2 (hy.weaken h (le_max_right i j)).2).trans
    (by rw [← two_mul]; exact mul_le_mul_of_nonneg_right ha (by positivity))

theorem exceptional {η : ℝ} (ha : 2 ≤ A) (hn : (N:ℝ) ≤ A) (he : 0 < η)
    (hu : η ≤ 1/2) (hr : 1/η ≤ A) : Bound A (errorCost η N) 10 := by
  have h₁ := Bound.zero zero_le_one le_rfl A
  have h₂ := Bound.one zero_le_two ha
  have h₃ := Bound.one (Nat.cast_nonneg _) hn
  have h₄ := (Bound.one (by positivity) hr).add h₁ ha
  have h₅ := Bound.zero he.le (hu.trans (by norm_num)) A
  exact ((h₃.mul ((h₂.mul h₄).add h₁ ha)).add (h₂.mul ((h₃.mul h₄).raise 2)) ha).mul
    ((h₃.mul h₅).add h₁ ha)

theorem peak_bound {C : ℝ} (ha : 2 ≤ A) (he : Real.exp 1 ≤ A)
    (hm : ((m+1:ℕ):ℝ) ≤ A) (hl : ((L^3:ℕ):ℝ) ≤ A) (h : 0 ≤ C) (hc : C ≤ A) :
    Bound A (Short.peakCap L m C) 6 := by
  have h₁ := Bound.zero zero_le_one le_rfl A
  have h₂ := Bound.one (Real.exp_pos _).le he
  have h₃ := (Bound.one (Nat.cast_nonneg _) hm).mul (Bound.one (Nat.cast_nonneg _) hl)
  exact h₂.mul (h₁.add ((Bound.one h hc).mul (h₂.mul h₃)) ha)

end Mott.Wind.Scale
