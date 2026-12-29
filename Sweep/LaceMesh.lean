module

public import Sweep.LaceLong
public import Sweep.LaceWindow
public import Sweep.WindowFactor

/-! # Comparing physical moments to arc power weighted by the retained length -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Wind.Resolvent.Lace
set_option synthInstance.maxSize 512

variable {α : Type} [Fintype α] {f g : Perm α} {x y z a b : α}
  {T P U : Finset α}
open Mott.Marks

variable {q l : α → ℝ} {d n : ℕ} {δ e : ℝ}

variable {ι : Type} [Fintype ι] [DecidableEq ι] (D : Switches ι α)
  {c : Toss ι} {Λ : ℝ}
variable {u : Fin d → P} {F : Perm α → ℝ}

variable {p : PairSettings} {L Q m : ℕ}
open Sweep.Chain

open Spray
variable (S H T₀ : Spray α) {r η κ : ℝ}


def moment (l q : α → ℝ) (d : ℕ) :=
  (fair ι).law.eval fun c => traceMoment (D.run c) l q d

theorem average_drop (hl : ∀ i, 0 ≤ l i) (hm : flow l univ ≤ 1) (q : α → ℝ) (d : ℕ) :
    |moment D l q d - independentMean D S l q d - meanGap D S l q d| ≤ missedPower D S q := by
  have he : moment D l q d =
      (blend ι S).eval (fun a => traceMoment (D.run a.1) l q d) := by
    rw [blend,Weighted.paired_eval]
    simp only [Weighted.eval_const,Spray.total,mul_one,moment]
  rw [he,independentMean,meanGap,← Weighted.eval_sub,← Weighted.eval_sub]
  refine ((blend ι S).abs_eval _).trans (Weighted.eval_mono _ fun a _ => ?_)
  rw [sub_sub_sub_cancel_right]
  exact trace_drop hl hm _ _ _ _

def toll (d : ℕ) (z : ℝ) := 2 + factor d + correction d*(z+2)

theorem toll_ge (d : ℕ) {z : ℝ} (hz : 0 ≤ z) : 2 ≤ toll d z := by
  have h := correction_nn d
  have h' := factor_ge d
  exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by linarith)) (by positivity)

theorem moment_bound (hr : ∀ x, S.p x = r) (hp : 0 < r) (hu : r ≤ 1/2)
    (hl : ∀ i, 0 ≤ l i) (hm : flow l univ ≤ 1)
    (hd : 0 ≤ δ) (hl' : ∀ i, l i ≤ δ) (hq : ∀ i, |q i| ≤ 1)
    {z B X A C : ℝ} (hz : 0 ≤ z) (d : ℕ)
    (h₁ : missedPower D S q ≤ A) (h₂ : currentSquare D S q ≤ B)
    (h₃ : |meanGap D S l q d| ≤ factor d*C) (h₄ : probesMean D S q ≤ X)
    (hn : n*δ*X ≤ (z+1)*C) (ht : (Fintype.card α:ℝ)^5 * Real.exp (-r*n) ≤ C) :
    |moment D l q d - led D S l q d| ≤ toll d z * (2*A+B+C) := by
  have ha : 0 ≤ A := le_trans (Weighted.eval_nonneg _ fun _ _ =>
    sum_nonneg fun _ _ => cost_nonneg _ _) h₁
  have hb : 0 ≤ B := le_trans (Weighted.eval_nonneg _ fun _ _ => sq_nonneg _) h₂
  have hc : 0 ≤ C := le_trans (by positivity) ht
  have hw := average_drop D S hl hm q d
  have hh := avg_length_loss D S hr hp hu hl hm hd hl' hq n d
  have hi := (mul_le_mul_of_nonneg_left h₄ (show (0:ℝ) ≤ n*δ by positivity)).trans hn
  have hm' := (abs_sub_le (moment D l q d) (independentMean D S l q d) (led D S l q d))
  have hk := (abs_sub_le (moment D l q d - independentMean D S l q d)
    (meanGap D S l q d) 0)
  rw [sub_zero,sub_zero] at hk
  have h₅ : 2 ≤ toll d z := toll_ge d hz
  have h₆ : factor d + correction d*(z+2) ≤ toll d z :=
    by unfold toll; linarith
  linarith only [hm',hk,h₁,h₂,h₃,hw,hh,ha,
    mul_le_mul_of_nonneg_right h₅ ha,mul_le_mul_of_nonneg_right h₅ hb,
    mul_le_mul_of_nonneg_right h₆ hc,mul_le_mul_of_nonneg_left (add_le_add hi ht)
      (correction_nn d)]

end Mott.Wind.Resolvent.Lace
