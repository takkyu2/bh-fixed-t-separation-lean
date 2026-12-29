module

public import Sweep.LegBudget
public import Sweep.SampleScale

/-! # From two-arc proportions to signed measurements of the long fraction and cycle squares -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Marks
set_option synthInstance.maxSize 512

variable {p n k l r : ℕ} {f g : Wiring p} {P : Finset (Fin p)}
  {x y a b z : Fin p} {i j h : Fin r} {X : Fin r → Fin p} {τ : Wiring r}


variable {S : Type} [Fintype S] {A : S → S → ℝ} {Y : Weighted (Tip S p)} {B : ℝ}
open Tip Profile

theorem bias_payment (hn : 0 < n) (hk : k ≤ n) (hij : i ≠ j) (X : Fin r → Fin p)
    (f : Wiring p) :
    |bias k (X i) (X j) f - payment X i j n (splitScore (X i) (X j)) f| ≤
      bias k (X i) (X j) f - payment X i j n (splitScore (X i) (X j)) f +
        2*(k/(n:ℝ)) + 5*flag (¬ Apart X n f) := by
  by_cases ha : Apart X n f
  · rw [payment,flag_one ha.inj,one_mul,flag_zero (not_not.mpr ha),mul_zero,add_zero]
    have hu := ha.calibrate hn hij hk
    refine le_trans ?_ hu
    rw [bias,splitScore]
    by_cases hs : f.SameCycle (X i) (X j)
    · rw [flag_one hs,ha.saturated hn hij hs]
      exact le_of_eq (by congr 1; ring)
    rw [flag_zero hs]
    exact le_of_eq (by congr 1; ring)
  rw [flag_one ha]
  have hs : -2 ≤ bias k (X i) (X j) f - payment X i j n (splitScore (X i) (X j)) f := by
    have ht := weight_unit hn f (roots X) (X i) (X j)
    have hu := flag_unit (Function.Injective X)
    have hv := mul_nonneg hu.1 ht.1
    have hw := (mul_le_of_le_one_left ht.1 hu.2).trans ht.2
    have hp := flag_nonneg (Long k f (X i) ∧ Long k f (X j))
    rw [bias,payment,splitScore,pairLong]
    by_cases h : f.SameCycle (X i) (X j)
    · rw [flag_one h]; linarith only [hv,hp]
    rw [flag_zero h]; linarith only [hw,hp]
  rw [abs_le]
  constructor <;> linarith only [hs,show (0:ℝ) ≤ k/(n:ℝ) by positivity]

def signedBias (A : S → S → ℝ) (k : ℕ) (u : Fin p → S) (f : Wiring p) :=
  (unif (Fin 2 → Fin p)).eval (fun X =>
    (A (u (X 0)) (u (f (X 0))) * A (u (X 1)) (u (f (X 1)))) * bias k (X 0) (X 1) f)

def signedPay (A : S → S → ℝ) (n : ℕ) (q : Tip S p) :=
  (unif (Fin 2 → Fin p)).eval (fun X =>
    sensor A (X 0) (X 1) q * payment X 0 1 n (splitScore (X 0) (X 1)) q.2)

theorem compare_signed [NeZero p] (hn : 0 < n) (hk : k ≤ n) (hA : ∀ z w, |A z w| ≤ 1)
    (q : Tip S p) :
    let U := unif (Fin 2 → Fin p)
    |signedBias A k (place q.1) q.2 - signedPay A n q| ≤
      second k q.2 - 2*gramMass q.2 -
        U.eval (fun X => mixed X 0 1 n (fun X => splitScore (X 0) (X 1)) q.2) +
        2*((k:ℝ)/n) + 5*((2:ℕ)^2 * (((n:ℝ)+1)/p)) := by
  let U := unif (Fin 2 → Fin p)
  have hij : (0 : Fin 2) ≠ 1 := by decide
  have hh := U.eval_close le_rfl fun X _ =>
    contract_sensor hA (X 0) (X 1) q (bias_payment hn hk hij X q.2)
  rw [U.eval_add,U.eval_mul,U.eval_add,U.const_eval (unif_total _),U.eval_sub,mean_bias hij] at hh
  exact hh.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (apart_error q.2 n 2)
    (by norm_num)))

end Mott.Marks
