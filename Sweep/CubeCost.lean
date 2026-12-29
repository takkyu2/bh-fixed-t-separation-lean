module

public import Sweep.CubeSplit

/-! # A spatial cost for local difference coefficients at each offset -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Spatial
set_option synthInstance.maxSize 512

open Sweep.Current Sweep.Bose ComplexConjugate
variable {L a : ℕ} [NeZero L] {x y k : Site L} {R : ℝ}
open Tags
variable {n : ℕ} {F : Site L → Site L → ℝ} {A : (Site L → ℝ) → ℝ}

theorem difference_cost (R : ℝ) (n : ℕ) (F : Site L → Site L → ℝ) :
    lowPrice R (amplitude (tests n F)) ≤
    #(ball (0:Site L) n) * ∑ o ∈ ball 0 n, (n:ℝ)^2 * bandPower R (F o) := by
  rw [show amplitude (tests n F) = _ from funext (amplitude_tests n F)]
  refine (finite_price R _ _).trans (mul_le_mul_of_nonneg_left
    (sum_le_sum fun o ho => ?_) (by positivity))
  exact (diff_low _ _ _).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr (mem_ball.mp ho)) 2)
    (band_nonnegative _ _))

def diffFactor (n : ℕ) := (Patch.width n:ℝ)^6 * (n:ℝ)^2

theorem difference_mean {Ω : Type} (W : Weighted Ω) (R : ℝ) (hw : Patch.width n ≤ L)
    {G : Ω → Site L → Site L → ℝ} {b : ℝ} (hb : 0 ≤ b)
    (hs : ∀ o ∈ ball (0 : Site L) n, W.eval (fun z => bandPower R (G z o)) ≤ b) :
    W.eval (fun z => lowPrice R (amplitude (tests n (G z)))) ≤ diffFactor n * b := by
  let S := ball (0:Site L) n
  have hh := W.eval_mono fun z _ => difference_cost R n (G z)
  rw [Weighted.eval_mul,Weighted.eval_sum] at hh
  have hn : (S.card:ℝ) ≤ (Patch.width n:ℝ)^3 := by
    have hi : #S ≤ Patch.width n^3 := by
      simpa only [S,Patch.sheet,card_product,card_univ,Fintype.card_fin,zero_add,one_mul]
        using ball_count hw (0:Site L) 0
    exact_mod_cast hi
  have hx := sum_le_card_nsmul S (fun o => W.eval (fun z => (n:ℝ)^2 * bandPower R (G z o)))
    ((n:ℝ)^2 * b) (fun o ho => by rw [Weighted.eval_mul]; exact mul_le_mul_of_nonneg_left (hs o ho) (sq_nonneg _))
  rw [nsmul_eq_mul] at hx
  refine hh.trans ((mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg _)).trans ?_)
  refine (mul_le_mul hn (mul_le_mul_of_nonneg_right hn (by positivity))
    (by positivity) (by positivity)).trans_eq ?_
  unfold diffFactor
  ring

end Mott.Spatial
