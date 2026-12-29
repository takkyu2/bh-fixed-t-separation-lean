module

public import Sweep.LacePlan
public import Sweep.WindowSigned

/-! # Length samples at density H per volume with H growing slowly -/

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



theorem sample_cap :
    (settings L H).b * (2 * (settings L H).n * ((L:ℝ)^3)⁻¹) ≤ 1 := by
  let w := g.units (le_refl _)
  have hb : w.Size (settings L H).b 3 0 0 := w.gain.power 3
  have ht := w.constant (x:=2) (by norm_num) (by norm_num)
  exact (hb.mul ((ht.mul (g.length le_rfl)).mul w.inverse)).shrink (by decide)

variable [NeZero L]

theorem sample_cost (hx : (L:ℝ)^3 ≤ X) (hq : Crowded s Q)
    (hy : (g.units hx).Size Y 0 1 1) (hr : (g.units hx).Size Φ (-300) 0 0) :
    Lace.cost (settings L H) α m ((L:ℝ)^3)⁻¹ (coarse L H) X Y Φ ≤ X / H := by
  let w := g.units hx
  have h₄ := w.constant (x:=4) (by norm_num) (by norm_num)
  have h₆ := w.constant (x:=6) (by norm_num) (by norm_num)
  have h₁₂ := w.constant (x:=12) (by norm_num) (by norm_num)
  have h₁₆ := w.constant (x:=16) (by norm_num) (by norm_num)
  have hb : w.Size (settings L H).b 3 0 0 := w.gain.power 3
  have he : w.Size (settings L H).e (-12) 0 0 := w.reciprocal.power 12
  have ht := ((h₄.mul hb).mul (g.length hx)).mul w.inverse
  have ha := ((h₆.mul hb).mul (((g.error hx hq).add ht).add he)).mul w.budget
  rw [add_right_comm ((settings L H).error α m)] at ha
  have hc := ((h₁₂.mul hb).mul (g.limit_size hx)).mul hy
  have hd := ((h₄.mul hb).mul (g.ratio_inv hx)).mul (g.early hx hq hy)
  have hf := (((h₆.mul (hb.power 2)).mul (g.ratio_inv hx)).mul (g.cap hx hq)).mul
    (((h₁₆.mul ((g.coarse_size hx).power 2)).mul ((g.length hx).power 3)).mul w.budget)
  have hj := (((h₆.mul hb).mul (g.limit_inv hx)).mul (((g.count hq hx).mul
    (g.length hx)).mul ((g.coarse_size hx).power 2))).toBudget
  have hi := ((((h₆.mul hb).mul (g.limit_inv hx)).mul ((g.loss hx hq).power 2)).mul hr).toBudget
  exact ((((((ha.add hc).add hd).add hf).add hj).add (g.coarse_tail hx hq)).add hi).within
    (by decide)

theorem sample_price (hq : Crowded s Q) (D : Switches ι α)
    (ho : Bound ((L:ℝ)^12) (((L:ℝ)^12)^18 * coverRisk D η s Q m F) 0) (hy : 0 ≤ Y) :
    let p := settings L H
    let Z := (L:ℝ)^3 + Y / (L:ℝ)^3
    Lace.cost p α m ((L:ℝ)^3)⁻¹ (coarse L H) Z Y
      (roundRisk D η (fine L H) s Q m F p.k p.R p.δ) ≤ Z / H := by
  intro p Z
  have hz : (L:ℝ)^3 ≤ Z := le_add_of_nonneg_right (by positivity)
  have hu : Y ≤ (L:ℝ)^3 * Z := by
    unfold Z; rw [mul_add,mul_div_cancel₀ _ g.volume.ne']
    exact le_add_of_nonneg_left (by positivity)
  exact g.sample_cost hz hq (((g.units hz).base.mul (g.units hz).budget).bound hy hu)
    (g.risk hz hq D ho)

theorem sample_compare (D : Switches ι α) (hb : D.Built) (hf : Embedded D s q₃)
    (hq : Crowded s Q) (ha : Adequate u L Q m F η)
    (ho : Bound ((L:ℝ)^12) (((L:ℝ)^12)^18 * coverRisk D η s Q m F) 0) (hr : η ≤ coarse L H)
    {l : α → ℝ} (hl : ∀ i, 0 ≤ l i) (hl' : ∀ i, l i ≤ ((L:ℝ)^3)⁻¹)
    (hm : flow l univ ≤ 1) (d : ℕ) (j : Axis) (c : Toss ι) :
    |Lace.meanGap D (g.sample α) l (q₃ j) d| ≤ Lace.factor d *
      (sharedCost L u.W ((flow (q₃ j) univ^2)^2) (baseMass s q₃ (D.run c)^2) / H) := by
  have hi := Lace.share D hb hf hq ha g.fits ho hr g.pins_small g.order g.retain
    g.sample_cap hl hl' (by positivity) hm d (hr.trans g.thinning) j c
  exact hi.trans (mul_le_mul_of_nonneg_left
    (g.sample_price hq D ho (fourthCost_pos _ _ (sq_nonneg _) (sq_nonneg _)))
    (zero_le_one.trans (Lace.factor_ge d)))

end Range

end Window

end Mott.Wind.Resolvent
