module

public import Sweep.RationLoss

/-! # Approximating the normalized winding by a fixed-range work functional -/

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

set_option exponentiation.threshold 250000000000

variable {d₀ b j C : ℕ} [NeZero b] {i : Axis}
variable {t p D : ℕ}

open Patch
variable {k R : ℕ}


variable {e l : ℕ} {u v : Site L}

variable {x : Scene τ L K n m d}

variable {hd : width R ≤ L} {q : ℕ} {B : ℝ} {f : Spatial.Survey R K n m → ℝ}

open Spatial.Bands

open Weighted
variable {W : Weighted (Spatial.Survey R K n m)} {G : Root τ L K n m d → Prop}
  {hd₁ : width k ≤ L} {hd₂ : width D ≤ L} {F : Root τ L K n m d → ℝ}
  {δ ε : ℝ}

variable {c z : ℝ} (U : P.Potential n)


def fineRate (j L : ℕ) :=
  (powerError L + 38/(L:ℝ))/2 + Real.sqrt (powerError L)*Real.sqrt (workLimit j)

def broadRate (j l : ℕ) := 36*(remaining j l * stressLimit j)

theorem fineRate_zero (j : ℕ) : Tendsto (fineRate j) atTop (𝓝 0) := by
  have he := (tendsto_const_nhds (x:=(38:ℝ))).div_atTop tendsto_natCast_atTop_atTop
  unfold fineRate
  simpa using (((powerError_zero.add he).div_const 2).add
    (powerError_zero.sqrt.mul_const (Real.sqrt (workLimit j))))

theorem broadRate_zero (j : ℕ) : Tendsto (broadRate j) atTop (𝓝 0) := by
  unfold broadRate
  simpa using ((remaining_zero j).mul_const (stressLimit j)).const_mul 36

theorem winding_local (h : Season a p C m w j) (hp : P.paid n) (hs : P.spectrum p n)
    (hf : P.family C p n) {v₀ g : ℝ} (hr : P.reports v₀ g n i) (hl : 2^l ≤ L)
    (u : Site L) :
    |Sweep.I v₀ g i L/L - (P.root n).eval (P.revenue n i (2^l) u)| ≤
      fineRate j L + broadRate j l := by
  let V := P.answer n i
  have he := P.stress_bound h hp hs hf (P.reports_small hr)
  have hh := P.work_limit h hp hs hf (P.reports_small hr)
  have hm := (P.mode_pair V i).trans (mul_le_mul (Real.sqrt_le_sqrt hr.2)
    (Real.sqrt_le_sqrt ((P.answer_control i n).1.trans hh)) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hd := P.dual_tail h hp hs hf (P.base_tame V) (zero_le_one.trans (stressLimit_one j))
    (P.stress_budget V (stressLimit_one j) he) hl i
  have hb := P.reduce_bill hp i
  rw [P.revenue_sum,fineRate,broadRate]
  change |Sweep.I v₀ g i L/L - (P.coreBill n i/2 - P.pair (P.currentAt i l) (P.baseValue V))| ≤ _
  rw [abs_le] at hm hd hb
  have hc := abs_le.mp hr.1
  rw [abs_le]
  constructor <;> linarith only [hm.1,hm.2,hd.1,hd.2,hb.1,hb.2,hc.1,hc.2]

end Mott.Scene.Trial
