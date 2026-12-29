module

public import Sweep.WindowIntensity

/-! # Probability of the two count tails and of long fine intervals -/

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

theorem rare (hd : d ≤ 60) (hn : 0 ≤ x) (hs : (L:ℝ)^216*x ≤ 1) :
    (g.units hx).Size x (-2400) (-((d:ℤ))) 0 := by
  have hg : (g.units hx).Size x 0 (-((d:ℤ)+1)) 0 := by
    have hr := ((g.units hx).inverse.power (d+1))
    simp only [zero_mul,neg_one_mul,Nat.cast_add,Nat.cast_one] at hr
    refine hr.bound hn ?_
    rw [inv_pow,← one_div,le_div_iff₀ (pow_pos g.volume _),← pow_mul,mul_comm]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ g.side (by omega : 3*(d+1) ≤ 216)) hn).trans hs
  simpa only [neg_add_cancel_right,neg_add_rev,zero_sub,add_assoc,add_left_comm,add_comm,
    neg_add_cancel,add_neg_cancel,add_zero] using hg.shift g.ample

theorem exp_size (hd : d ≤ 60) (he : x ≤ -(H:ℝ)) :
    (g.units hx).Size (Real.exp x) (-2400) (-((d:ℤ))) 0 :=
  g.rare hx hd (Real.exp_pos x).le
    ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) (by positivity)).trans g.thin)

theorem short_tail :
    -fine L H * (settings L H).k ≤ -(H:ℝ) := by
  rw [neg_mul,neg_le_neg_iff,fine,div_mul_eq_mul_div,le_div_iff₀ g.volume]
  have hh := g.step_lower (by decide : 220 ≤ 2400)
  refine (mul_le_mul_of_nonneg_left hh g.pos.le).trans ?_
  have ht : 2 * (H:ℝ)^221 ≤ (H:ℝ)^250 := by
    refine (mul_le_mul_of_nonneg_right (show 2 ≤ (H:ℝ) by linarith only [g.large])
    (show 0 ≤ (H:ℝ)^221 by positivity)).trans ?_
    rw [← pow_succ']
    exact pow_le_pow_right₀ g.one (by decide : 222 ≤ 250)
  exact ((mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α:=ℝ) (settings L H).k))).trans'
      (le_of_eq (by dsimp [settings]; ring))

variable [NeZero L] (hq : Crowded s Q)
include hq

theorem many :
    2*fine L H*Fintype.card α - (settings L H).δ ≤ -(H:ℝ) := by
  let w := g.units (le_refl _)
  have ht := ((w.constant (x:=2) (by norm_num) (by norm_num)).mul
    (g.fine_size (le_refl _))).mul (g.count hq (le_refl _))
  have hb : w.Size (2*fine L H*Fintype.card α + (H:ℝ)) 260 0 0 :=
    (ht.add w.gain).weaken (by decide)
  have ha : 2*fine L H*Fintype.card α + (H:ℝ) ≤ (settings L H).δ := by
    simpa [settings] using hb.2
  linarith only [ha]

theorem excess :
    2*coarse L H*Fintype.card α - (settings L H).b ≤ -(H:ℝ) := by
  have ht := (g.coarse_size (le_refl _)).mul (g.count hq (le_refl _))
  have hb : coarse L H*Fintype.card α ≤ (H:ℝ)^2 := by
    have hh : (g.units (le_refl _)).Size (coarse L H*Fintype.card α) 2 0 0 := ht
    simpa using hh.2
  have hy := le_self_pow₀ g.one (by decide : 2 ≠ 0)
  have ha := mul_le_mul_of_nonneg_right (show 3 ≤ (H:ℝ) by linarith only [g.large])
    (sq_nonneg (H:ℝ))
  dsimp [settings]
  linarith only [ha,hb,hy]

end Range

end Window

end Mott.Wind.Resolvent
