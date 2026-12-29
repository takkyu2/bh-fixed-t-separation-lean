module

public import Sweep.KnotCore

/-! # A volume-uniform cost of deleting exceptional samples and small components -/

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

set_option exponentiation.threshold 5000000

open Patch
variable {p j k R C : ℕ}

variable {u t D : ℕ}

variable (x : Scene τ L K n m d)

variable {i : Axis}


omit [NeZero K] [NeZero L] [Fintype τ] [DecidableEq τ] in
theorem surcharge_bound :
    P.surcharge * (P.A.Q * (2/(L:ℝ)^2)) + 5*(2/(L:ℝ)^3) ≤ 38/(L:ℝ) := by
  have hl := P.hi.mass.side
  have ht := P.hi.rone
  have h₁ : P.surcharge ≤ 14*(P.A.t:ℝ)^2 := by
    have hb : (P.A.m:ℝ)^2 ≤ (P.A.t:ℝ)^2 :=
      pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr P.hi.length) _
    unfold surcharge
    linarith only [hb,one_le_pow₀ (n:=2) ht]
  have h₂ : P.surcharge * P.A.Q ≤ 14*(L:ℝ) := by
    refine (mul_le_mul h₁ (Nat.cast_le.mpr P.hi.boxes) (by positivity) (by positivity)).trans ?_
    rw [mul_assoc,← pow_succ]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast P.hi.room_for (by decide : 3 ≤ 100000))
      (by norm_num)
  rw [← mul_assoc]
  refine (add_le_add (mul_le_mul_of_nonneg_right h₂ (by positivity))
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2)
      (by positivity) (le_self_pow₀ hl (by decide : 3 ≠ 0))) (by norm_num))).trans_eq ?_
  field_simp
  ring

def coreBill (n : ℕ) (i : Axis) :=
  (P.law n).eval (fun x => P.keptEnergy x i / (L:ℝ)^3)

theorem reduce_bill (hp : P.paid n) (i : Axis) :
    |P.bill n i - P.coreBill n i| ≤ 38/(L:ℝ) := by
  rw [bill,coreBill,← Weighted.eval_div,← Weighted.eval_sub]
  refine ((P.law n).abs_eval _).trans ?_
  have hh := (P.law n).eval_mono fun x _ => P.difference_price x i
  rw [Weighted.eval_add,Weighted.eval_mul,Weighted.eval_mul] at hh
  simp only [← sub_div,abs_div,abs_of_nonneg (by positivity : (0:ℝ) ≤ (L:ℝ)^3),
    Weighted.eval_div]
  refine (div_le_div_of_nonneg_right hh (by positivity)).trans ?_
  rw [add_div,mul_div_assoc,mul_div_assoc]
  have he := P.excess_mass hp
  rw [Weighted.eval_div] at he
  exact (add_le_add (mul_le_mul_of_nonneg_left he (by unfold surcharge; positivity))
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (P.loss_paid hp) (by positivity))
      (by norm_num))).trans P.surcharge_bound

end Mott.Scene.Trial
