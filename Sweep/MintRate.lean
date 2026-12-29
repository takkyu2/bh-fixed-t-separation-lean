module

public import Sweep.MintLaw

/-! # Pointwise trimming and the dyadic approximation for a weighted scene -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Scene.Trial
set_option synthInstance.maxSize 512


open Wind Wind.Resolvent Wind.Full Spatial Sweep.Chain Sweep.FilmEnergy
variable {τ : Type} {L M K n m d a : ℕ} [NeZero K] [NeZero L] [NeZero M]
  [Fintype τ] [DecidableEq τ] {s r w : ℝ} {cal : Calendar τ m d}

variable (P : Trial cal s r w a L K)

set_option exponentiation.threshold 2500000

open Patch Spatial.Bands Weighted
variable {p C j l b : ℕ} [NeZero b] {i : Axis} {u v : Site L}
  {v₀ g z δ : ℝ} (W : Scene τ L K n m d → ℝ) (U : P.Potential n)
  (hW : ∀ x, W x ∈ Set.Icc (0:ℝ) 1)


include hW

theorem allot_difference (hp : P.paid n) (i : Axis) :
    |P.whole W i - P.central W i| ≤ 38/(L:ℝ) := by
  rw [whole,central,← Weighted.eval_div,← Weighted.eval_sub]
  refine ((P.law n).abs_eval _).trans ?_
  have hh := (P.law n).eval_mono fun x _ =>
    (mul_le_of_le_one_left (abs_nonneg _) (hW x).2).trans (P.difference_price x i)
  rw [Weighted.eval_add,Weighted.eval_mul,Weighted.eval_mul] at hh
  simp only [← sub_div,← mul_sub,abs_mul,abs_of_nonneg (hW _).1,abs_div,abs_of_nonneg (by positivity : (0:ℝ) ≤ (L:ℝ)^3),
    Weighted.eval_div]
  refine (div_le_div_of_nonneg_right hh (by positivity)).trans ?_
  rw [add_div,mul_div_assoc,mul_div_assoc]
  have he := P.excess_mass hp
  rw [Weighted.eval_div] at he
  exact (add_le_add (mul_le_mul_of_nonneg_left he (by unfold surcharge; positivity))
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (P.loss_paid hp) (by positivity))
      (by norm_num))).trans P.surcharge_bound


theorem allot_local (ha : P.audited p C j v₀ g n i) (hl : 2^l ≤ L) :
    |P.whole W i/2 - (P.root n).eval (allot W (P.revenue n i (2^l) 0))| ≤
      fineRate j L + broadRate j l := by
  let V := P.answer n i
  have hm := (P.mode_allot W V hW i).trans (mul_le_mul (Real.sqrt_le_sqrt ha.2.2.2.2.2)
    (Real.sqrt_le_sqrt ((P.answer_control i n).1.trans ha.cost))
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hd := P.dual_tail ha.1 ha.2.1 ha.2.2.1 ha.2.2.2.1
    (P.modified W (P.base_tame V) hW) (zero_le_one.trans (stressLimit_one j))
    (P.stress_budget V (stressLimit_one j) ha.stress) hl i
  have hb := P.allot_difference W hW ha.2.1 i
  rw [P.revenue_allot,fineRate,broadRate]
  change |P.whole W i/2 - (P.central W i/2 -
    P.pair (P.currentAt i l) (allot W (P.baseValue V)))| ≤ _
  rw [abs_le] at hm hd hb
  have hc : 0 ≤ powerError L := by unfold powerError; positivity
  rw [abs_le]
  constructor <;> linarith only [hm.1,hm.2,hd.1,hd.2,hb.1,hb.2,hc]

theorem allot_small (ha : P.audited p C j v₀ g n i) (hl : 2^l ≤ L)
    (hz : 0 < z) (hd : (P.law n).eval W ≤ δ) :
    P.whole W i ≤ 2*(fineRate j L + broadRate j l + losses (2^l) (stressLimit j) z δ) := by
  have hc := (le_abs_self _).trans (P.allot_local W hW ha hl)
  have hu := P.revenue_loses ha.stress hz hl 0 δ (fun y => W y.2)
    (fun y _ => hW y.2) (by rwa [P.marginal])
  have he : (P.root n).eval (allot W (P.revenue n i (2^l) 0)) ≤
      losses (2^l) (stressLimit j) z δ := by
    refine le_trans (eval_mono _ fun y _ => ?_) hu
    exact mul_le_mul_of_nonneg_left (le_abs_self _) (hW _).1
  linarith only [hc,he]

end Mott.Scene.Trial
