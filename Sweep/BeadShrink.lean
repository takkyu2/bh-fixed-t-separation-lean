module

public import Sweep.FoldShrink
public import Sweep.BeadLimit

/-! # Volume-normalized joint error for the marked mass and the winding moments -/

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


open TestSet
variable {Q J k n t d F : ℕ} {R η κ' : ℝ}

open Wind.Twin



variable {v C X Y : ℝ} {A : Cutoffs}

set_option maxHeartbeats 1200000 in
theorem bead_shrink (g : Window.Range L H Q m) (hv : 0 ≤ v) (h : Y ≤ 1)
    (hc : shrink Q m A v C ≤ X)
    (hh : R ≤ Bead.margin L e (Window.remainder L Q m H A ((L:ℝ)^2)
      (costV v C * ((L:ℝ)^3)^2) (48018 * (3*v*(L:ℝ)^3))
      (48018^2 * (costV v C * ((L:ℝ)^3)^2))) + 3*Y + 1) :
    R/(L:ℝ)^3 ≤ Bead.overhead L e * (X/H) + 3*(Nat.log 2 L:ℝ)⁻¹ := by
  let T := Window.remainder L Q m H A ((L:ℝ)^2)
    (costV v C * ((L:ℝ)^3)^2) (48018 * (3*v*(L:ℝ)^3))
    (48018^2 * (costV v C * ((L:ℝ)^3)^2))
  have hT : 0 ≤ T := by
    have := costV_pos v C
    exact Window.remainder_pos _ _ _ _ _ (by positivity) (by positivity) (by positivity) (by positivity)
  have hd := shrink_bound (coef₀ := 0) (X := 0) (R := T + 3*1+1)
    (v := v) (C := C) (A := A) g (le_refl 1)
    (by rw [zero_mul,zero_sub,abs_neg,abs_of_nonneg (by positivity)])
  rw [zero_mul,zero_sub,abs_neg] at hd
  have ha := (le_abs_self _).trans ((le_div_iff₀ g.pos).mpr (hd.trans hc))
  have he : 2 ≤ Bead.overhead L e := Lace.toll_ge _ (sq_nonneg _)
  have hu := mul_le_mul_of_nonneg_left ha (Bead.overhead_nn L e)
  refine le_trans ?_ (add_le_add hu (le_refl _))
  rw [← mul_div_assoc,div_add' _ _ _ g.volume.ne',div_le_div_iff_of_pos_right g.volume]
  change R ≤ Bead.margin L e T + 3*Y + 1 at hh
  unfold Bead.margin at hh
  linarith only [hh,h,he]

end Mott.Wind.Scale
