module

public import Sweep.BlurCharge

/-! # Power decay of the smoothed current above the polylogarithmic scale -/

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

variable {d₀ b j h C : ℕ} [NeZero b] {i : Axis}
variable {t p D : ℕ}


theorem strong_charge (hs : P.spectrum p n) (hp : 1 ≤ t) (ht : (Nat.log 2 L)^p ≤ t)
    (h₀ : t^5000000 ≤ b) (hb : b ≤ L) (i : Axis)
    {c : ℝ} (hc : (P.root n).eval (fun x => P.field i x ^ 2) ≤ c) :
    (b:ℝ)^2 * (P.root n).eval (fun x => broad b (P.field i) x ^ 2) * t ≤ 13+2197*c := by
  have hz : (0:ℝ) < t := Nat.cast_pos.mpr hp
  have hr : (0:ℝ) < b := by exact_mod_cast NeZero.pos _
  have hu : (t^2)^1000 ≤ marks L := by
    apply below_marks
    rw [← pow_mul,← pow_mul]
    exact (Nat.pow_le_pow_right hp (by decide : 2*1000*2400 ≤ 5000000)).trans (h₀.trans hb)
  let R := (t^2)^100000
  have hw : R^2 ≤ b := by
    unfold R
    rw [← pow_mul,← pow_mul]
    exact (Nat.pow_le_pow_right hp (by decide : 2*100000*2 ≤ 5000000)).trans h₀
  have hh := hs (t^2) (ht.trans (Nat.le_self_pow (by decide) _)) hu R le_rfl
    ((Nat.le_self_pow (by decide : 2 ≠ 0) _).trans (hw.trans hb))
  have h₁ : (P.law n).eval (low R) / (L:ℝ)^3 * t ≤ 1 := by
    apply le_of_mul_le_mul_right _ hz
    rw [mul_assoc,← pow_two,one_mul]
    change (P.law n).eval (low R) / (L:ℝ)^3 * ((t^2:ℕ):ℝ) ≤ _ at hh
    rw [Nat.cast_pow t 2] at hh
    have hlow : (Nat.log 2 L:ℝ)^p ≤ t := by exact_mod_cast ht
    exact hh.trans hlow
  refine (mul_le_mul_of_nonneg_right
    (P.charge hb (R := R) (by exact_mod_cast hw) i n) hz.le).trans ?_
  rw [add_mul,mul_assoc]
  refine add_le_add (mul_le_of_le_one_right (by norm_num) h₁) ?_
  rw [mul_right_comm,div_mul_eq_mul_div]
  have ht' : (t:ℝ) ≤ b := Nat.cast_le.mpr
    ((Nat.le_self_pow (by decide : 5000000 ≠ 0) t).trans h₀)
  exact mul_le_mul ((div_le_iff₀ hr).mpr (mul_le_mul_of_nonneg_left ht' (by norm_num)))
    hc ((P.root n).eval_nonneg fun _ _ => sq_nonneg _) (by norm_num)

end Mott.Scene.Trial
