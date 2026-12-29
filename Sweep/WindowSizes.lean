module

public import Sweep.WindowRange

/-! # Monomial bounds for the two retention rates and lengths -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Wind.Resolvent
set_option synthInstance.maxSize 512


namespace Window

variable {h V X x y : ℝ} {i j k a b c : ℤ}

variable {H L Q m F d : ℕ} {α ι : Type} [Fintype α] [Fintype ι] [DecidableEq ι]
  {u : Cutoffs} {s : α → Site L} {q₃ : Axis → α → ℝ} {η Φ Y : ℝ}

open Sweep.Chain TestSet Spray Mott.Wind.Scale


namespace Range
variable (g : Range L H Q m)
include g

theorem count [NeZero L] (hq : Crowded s Q) (hx : (L:ℝ)^3 ≤ X) :
    (g.units hx).Size (Fintype.card α) 1 1 0 := by
  have ht := crowded_card hq univ
  rw [card_univ] at ht
  exact (((g.units hx).gain.bound (Nat.cast_nonneg _) g.bound).mul (g.units hx).base).bound
    (Nat.cast_nonneg _) ht

theorem order : coarse L H ≤ fine L H :=
  div_le_div_of_nonneg_right (le_self_pow₀ g.one (by decide)) g.volume.le

theorem retain : fine L H ≤ 1/2 := by
  let w := g.units (le_refl _)
  have hb := (w.constant (x:=2) (by norm_num) (by norm_num)).mul (w.gain.power 250)
  rw [fine,div_le_div_iff₀ g.volume (by norm_num),mul_comm,one_mul]
  exact (hb.shift g.ample).fit (by decide)

theorem coarse_size (hx : (L:ℝ)^3 ≤ X) :
    (g.units hx).Size (coarse L H) 1 (-1) 0 :=
  (g.units hx).gain.div (g.units hx).inverse

theorem fine_size (hx : (L:ℝ)^3 ≤ X) :
    (g.units hx).Size (fine L H) 250 (-1) 0 :=
  ((g.units hx).gain.power 250).div (g.units hx).inverse

theorem length (hx : (L:ℝ)^3 ≤ X) :
    (g.units hx).Size (settings L H).n (-60) 1 0 :=
  ((g.units hx).base.mul ((g.units hx).reciprocal.power 60)).bound (Nat.cast_nonneg _) (g.step_upper _)

theorem fine_length (hx : (L:ℝ)^3 ≤ X) :
    (g.units hx).Size (settings L H).k (-220) 1 0 :=
  ((g.units hx).base.mul ((g.units hx).reciprocal.power 220)).bound (Nat.cast_nonneg _) (g.step_upper _)

theorem length_inv (hx : (L:ℝ)^3 ≤ X) :
    (g.units hx).Size ((settings L H).n:ℝ)⁻¹ 61 (-1) 0 := by
  let w := g.units hx
  exact (((w.constant (x:=2) (by norm_num) (by norm_num)).mul
    (w.gain.power 60)).mul w.inverse).bound (by positivity) (g.step_inv (by decide : 60 ≤ 2400))

theorem thinning : coarse L H ≤ 1/(2*(settings L H).n) := by
  let w := g.units (le_refl _)
  have ht := (g.coarse_size (le_refl _)).mul
    ((w.constant (x:=2) (by norm_num) (by norm_num)).mul (g.length (le_refl _)))
  have hn : 0 < (settings L H).n := g.step_size (by decide : 60 ≤ 2400)
  exact (le_div_iff₀ (by positivity)).mpr (ht.shrink (by decide))

theorem fits : (settings L H).Fits L Q := by
  let w := g.units (le_refl _)
  have h₂ := w.constant (x:=2) (by norm_num) (by norm_num)
  have hQ := w.gain.bound (Nat.cast_nonneg _) g.bound
  have hh := g.pos
  have hv := g.volume
  refine ⟨g.positive,?_,g.step_size (by decide : 60 ≤ 2400),?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · dsimp [settings]; positivity
  · dsimp [settings]; positivity
  · dsimp [settings]; positivity
  · dsimp [settings]; positivity
  · dsimp [settings]; positivity
  · exact (w.reciprocal.power 12).shrink (by decide)
  · dsimp [settings]; positivity
  · exact (((h₂.mul (w.gain.power 260)).mul hQ).shift g.ample).fit (by decide)
  · exact ((h₂.mul hQ).mul (w.base.mul (w.reciprocal.power 2))).fit (by decide)
  exact ((g.fine_length (le_refl _)).mul hQ).ratio (m:=210) (by decide)

end Range

end Window

end Mott.Wind.Resolvent
