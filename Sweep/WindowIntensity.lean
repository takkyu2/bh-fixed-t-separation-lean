module

public import Sweep.WindowSizes

/-! # Intensity and normalization losses with integer arc lengths -/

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

variable (hx : (L:ℝ)^3 ≤ X)

theorem floor_inv :
    (g.units hx).Size (settings L H).Λ⁻¹ 2 (-1) 0 := by
  dsimp [settings]; rw [mul_inv,← inv_pow ((H:ℝ)⁻¹),inv_inv]
  exact (g.units hx).inverse.mul ((g.units hx).gain.power 2)

theorem noise_inv :
    (g.units hx).Size (settings L H).R⁻¹ 850 (-1) 0 := by
  dsimp [settings]; rw [mul_inv,← inv_pow ((H:ℝ)⁻¹),inv_inv]
  exact (g.units hx).inverse.mul ((g.units hx).gain.power 850)

theorem limit_inv :
    (g.units hx).Size (settings L H).γ⁻¹ 28 1 0 := by
  dsimp [settings]; rw [mul_inv,← inv_pow ((H:ℝ)⁻¹),inv_inv,inv_inv]
  exact (g.units hx).base.mul ((g.units hx).gain.power 28)

theorem ratio_inv :
    (g.units hx).Size (settings L H).e⁻¹ 12 0 0 := by
  dsimp [settings]; rw [← inv_pow,inv_inv]
  exact (g.units hx).gain.power 12

variable [NeZero L] (hq : Crowded s Q)
include hq

theorem cap :
    (g.units hx).Size (strengthCap α (settings L H).n (settings L H).Λ) 126 (-1) 0 := by
  have hi := (g.length_inv hx).squareInv.mul (g.floor_inv hx)
  rw [← mul_inv] at hi
  exact ((g.count hq hx).power 2).div hi

theorem loss :
    (g.units hx).Size (pairLoss α (settings L H).n (settings L H).Λ) 67 0 0 :=
  (g.units hx).single.add ((g.length hx).mul (g.cap hx hq))

theorem error :
    (g.units hx).Size ((settings L H).error α m) (-75) 0 0 := by
  let w := g.units hx
  have h₂ := w.constant (x:=2) (by norm_num) (by norm_num)
  have h₄ := w.constant (x:=4) (by norm_num) (by norm_num)
  have hm := (w.gain.bound (Nat.cast_nonneg _) g.small).shift g.ample
  have hu : w.Size ((settings L H).R + m) (-849) 1 0 :=
    (w.base.mul (w.reciprocal.power 850)).add hm
  have ht : w.Size ((settings L H).δ^2 * ((settings L H).R + m) +
      (settings L H).ρ * Fintype.card α) (-208) 1 0 :=
    (((w.gain.power 260).power 2).mul hu).add
      ((w.reciprocal.power 210).mul (g.count hq hx))
  have h₁ := (g.length hx).mul ((g.cap hx hq).mul
    ((h₂.mul (g.fine_length hx)).div (g.floor_inv hx)))
  have h₃ := ((h₄.mul ht).add (h₄.mul (g.fine_length hx))).mul (g.cap hx hq)
  exact (h₁.add h₃).weaken (by decide)

end Range

end Window

end Mott.Wind.Resolvent
