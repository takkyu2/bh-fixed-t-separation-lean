module

public import Mott.Coefficient

/-! # Regular charges have neighboring coefficients within a fourth-root volume error -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott.Weighted
set_option synthInstance.maxSize 512

variable {Ω : Type} {P : Weighted Ω} {Q : Ω → ℤ} {X Y : Ω → ℝ} {a b v u : ℝ}

theorem coupon (d x a : ℝ) (p : Prop) :
    |d * (a * flag p - x * flag p)| ≤ (x-a)^2 + d^2 * flag p := by
  by_cases hp : p
  · rw [flag_one hp,mul_one,mul_one,mul_one]
    exact abs_le.mpr ⟨by nlinarith [sq_nonneg (x-a-d),sq_nonneg (x-a+d)],
      by nlinarith [sq_nonneg (x-a-d),sq_nonneg (x-a+d)]⟩
  rw [flag_zero hp]; simp [sq_nonneg]

theorem eval_abs_le {f g : Ω → ℝ} (h : ∀ z ∈ P.dom, |f z| ≤ g z) :
    |P.eval f| ≤ P.eval g := by
  have hh := P.eval_mono (f := fun z => -f z) (g := g)
    (fun z hz => (neg_le_abs (f z)).trans (h z hz))
  rw [P.eval_neg] at hh
  exact abs_le.mpr ⟨neg_le.mp hh,P.eval_mono fun z hz => (le_abs_self _).trans (h z hz)⟩

theorem Slides.neighbor (h : P.Slides Q X Y b) (k : ℤ) (a d : ℝ) :
    |d * (a * (P.level Q (k+1) - P.level Q k))| ≤
      P.eval (scatter Q X Y a) + d^2 * (P.level Q (k+1) + P.level Q k) := by
  have hb : P.eval (fun z => X z * flag (Q z = k)) =
      P.eval (fun z => Y z * flag (Q z = k+1)) := by
    simpa only [add_left_inj] using h.balance (fun j => flag (j = k+1))
  have hh := eval_abs_le (P := P)
    (f := fun z => d*(a*flag (Q z = k+1) - Y z*flag (Q z = k+1)) -
      d*(a*flag (Q z = k) - X z*flag (Q z = k)))
    (g := fun z => scatter Q X Y a z + d^2*(flag (Q z = k+1)+flag (Q z = k)))
    (fun z _ => (abs_sub _ _).trans ((add_le_add (coupon d (Y z) a _) (coupon d (X z) a _)).trans
      (by unfold scatter; linarith only [sq_nonneg (Q z : ℝ)])))
  simp only [eval_sub,eval_mul,eval_add,hb] at hh
  rw [level,level,event_flag,event_flag]
  convert hh using 2
  ring

end Mott.Weighted

