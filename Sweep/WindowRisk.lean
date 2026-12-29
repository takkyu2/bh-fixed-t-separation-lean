module

public import Sweep.WindowTails

/-! # Summed probability of failures of the fine marks and contact estimates -/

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

theorem cubic (hh : (g.units hx).Size x i (-1) 0) :
    (g.units hx).Size (x * (L:ℝ)^2) (i-2400) 0 0 := by
  have ht := g.pos
  have hl := zero_lt_one.trans_le g.side
  refine ⟨mul_nonneg hh.1 (sq_nonneg _),(mul_le_mul_of_nonneg_right hh.2 (sq_nonneg _)).trans ?_⟩
  rw [zpow_zero,zpow_zero,mul_one,mul_one,mul_one,zpow_sub₀ ht.ne',_root_.zpow_neg_one,
    show (H:ℝ)^(2400:ℤ) = (H:ℝ)^(2400:ℕ) by norm_cast]
  apply le_trans _ (div_le_div_of_nonneg_left (by positivity : 0 ≤ (H:ℝ)^i)
    (pow_pos ht _) g.space)
  exact le_of_eq (by field_simp)

variable [NeZero L] (hq : Crowded s Q)
include hq

theorem noise :
    (g.units hx).Size (gapCost L Q * Fintype.card α / (settings L H).R^2)
      (-696) 0 0 := by
  let w := g.units hx
  have h₀ := w.constant (x:=66) (by norm_num) (by norm_num)
  have hQ := w.gain.bound (Nat.cast_nonneg _) g.bound
  have ht := g.cubic hx (((h₀.mul (hQ.power 2)).mul (g.count hq hx)).div (g.noise_inv hx).squareInv)
  unfold gapCost
  rw [show 66 * (Q:ℝ)^2 * (L:ℝ)^2 * Fintype.card α / (settings L H).R^2 =
      66 * (Q:ℝ)^2 * Fintype.card α / (settings L H).R^2 * (L:ℝ)^2 by ring]
  exact ht

theorem risk (D : Switches ι α)
    (ho : Bound ((L:ℝ)^12) (((L:ℝ)^12)^18 * coverRisk D η s Q m F) 0) :
    let p := settings L H
    (g.units hx).Size (roundRisk D η (fine L H) s Q m F p.k p.R p.δ) (-300) 0 0 := by
  intro p
  have ha := ho.2
  rw [pow_zero,← pow_mul] at ha
  have h₁ := g.rare hx (by decide : 0 ≤ 60) (coverRisk_nn _ _ _ _ _ _) ha
  have h₂ := ((g.count hq hx).power 2).mul (g.exp_size hx (by decide : 2 ≤ 60) g.short_tail)
  have h₃ := g.exp_size hx (by decide : 0 ≤ 60) (g.many hq)
  exact (((h₁.add h₂).add h₃).add (g.noise hx hq)).weaken (by decide)

theorem coarse_tail :
    (g.units hx).Size ((Fintype.card α:ℝ)^4 *
      Real.exp (2*coarse L H*Fintype.card α-(settings L H).b)) (-2396) 0 1 := by
  exact (((g.count hq hx).power 4).mul
    (g.exp_size hx (by decide : 3 ≤ 60) (g.excess hq))).toBudget

end Range

end Window

end Mott.Wind.Resolvent
