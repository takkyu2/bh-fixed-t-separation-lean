module

public import Sweep.WindowRisk

/-! # All six covariance errors are small compared with the fourth moment allowance -/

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

theorem limit_size :
    (g.units hx).Size (settings L H).γ (-28) (-1) 0 :=
  (g.units hx).inverse.mul ((g.units hx).reciprocal.power 28)

variable [NeZero L] (hq : Crowded s Q)
include hq

theorem early (hy : (g.units hx).Size Y 0 1 1) :
    (g.units hx).Size (earlyBudget (Fintype.card α) (settings L H).n (coarse L H)
      (settings L H).γ X Y) (-26) 0 1 := by
  have ht := (g.limit_inv hx).mul (((g.count hq hx).mul (g.length hx)).mul
    ((g.coarse_size hx).power 2))
  have hh := ((g.coarse_size hx).mul (g.length hx)).mul (g.units hx).budget
  exact (hh.add ((g.limit_size hx).mul hy)).add ht.toBudget

theorem bill (hy : (g.units hx).Size Y 0 1 1)
    (hr : (g.units hx).Size Φ (-300) 0 0) :
    pairBill (settings L H) α m (coarse L H) X Y Φ ≤ X / H := by
  let w := g.units hx
  have h₂ := w.constant (x:=2) (by norm_num) (by norm_num)
  have h₄ := w.constant (x:=4) (by norm_num) (by norm_num)
  have h₆ := w.constant (x:=6) (by norm_num) (by norm_num)
  have h₁₆ := w.constant (x:=16) (by norm_num) (by norm_num)
  have hb : w.Size (settings L H).b 3 0 0 := w.gain.power 3
  have he : w.Size (settings L H).e (-12) 0 0 := w.reciprocal.power 12
  have ha := ((h₄.mul hb).mul ((g.error hx hq).add he)).mul w.budget
  have hc := ((h₄.mul hb).mul (g.limit_size hx)).mul hy
  have hd := ((h₂.mul hb).mul (g.ratio_inv hx)).mul (g.early hx hq hy)
  have hf := ((h₆.mul (g.ratio_inv hx)).mul (g.cap hx hq)).mul
    (((h₁₆.mul ((g.coarse_size hx).power 2)).mul ((g.length hx).power 3)).mul w.budget)
  have hi := ((((h₄.mul hb).mul (g.limit_inv hx)).mul ((g.loss hx hq).power 2)).mul hr).toBudget
  exact (((((ha.add hc).add hd).add hf).add (g.coarse_tail hx hq)).add hi).within (by decide)

theorem price (D : Switches ι α)
    (ho : Bound ((L:ℝ)^12) (((L:ℝ)^12)^18 * coverRisk D η s Q m F) 0)
    (hy : 0 ≤ Y) :
    let p := settings L H
    let Z := (L:ℝ)^3 + Y / (L:ℝ)^3
    pairBill p α m (coarse L H) Z Y (roundRisk D η (fine L H) s Q m F p.k p.R p.δ) ≤ Z / H := by
  intro p Z
  have hz : (L:ℝ)^3 ≤ Z := le_add_of_nonneg_right (by positivity)
  have hu : Y ≤ (L:ℝ)^3 * Z := by
    unfold Z; rw [mul_add,mul_div_cancel₀ _ g.volume.ne']
    exact le_add_of_nonneg_left (by positivity)
  exact g.bill hz hq (((g.units hz).base.mul (g.units hz).budget).bound hy hu) (g.risk hz hq D ho)

end Range

end Window

end Mott.Wind.Resolvent
