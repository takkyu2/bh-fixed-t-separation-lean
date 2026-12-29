module

public import Sweep.BlurError

/-! # Volume-independent quadratic cost of replacing the current by its local proxy -/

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


theorem proxy_billed (ha : P.access C n) (hp : P.paid n) (i : Axis)
    (hu : Wide a C m w 5000000 j) (hw : Wide a C m w 600000 h)
    (hj : j^1000 ≤ marks L) :
    (P.root n).eval (fun x => (P.field i x - preview j (j^200) i x)^2) * (j:ℝ)^400 ≤
      Weighted.tailCap h 4 10 + 12 := by
  have hh := hu.pos
  have hz := hu.cast_pos
  have hl : (0:ℝ) < L := by exact_mod_cast NeZero.pos L
  have ht : (j:ℝ)^970 ≤ (L:ℝ)^12 := by
    exact_mod_cast (((Nat.pow_le_pow_right hh (by decide : 970 ≤ 1000)).trans hj).trans
      ((Nat.le_self_pow (by decide : 2400 ≠ 0) _).trans (marks_side _))).trans
        (Nat.le_self_pow (by decide : 12 ≠ 0) _)
  have he := (P.root n).eval_mono (fun x _ => P.clip_error x i j (pow_pos hh 200))
  rw [Weighted.eval_add,Weighted.eval_div,Weighted.eval_mul,Weighted.eval_add,
    ← Weighted.event_flag,← Weighted.event_flag,Nat.cast_pow,← pow_mul] at he
  refine (mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ (j:ℝ)^400)).trans ?_
  rw [add_mul,div_mul_cancel₀ _ (by positivity)]
  refine add_le_add (P.load_moment ha 4 hw) ?_
  have hy := (P.exceptional_root hp).trans
    (div_le_div_of_nonneg_left zero_le_two (by positivity) ht)
  have hb := add_le_add (P.approximate hu ha hp hj) hy
  rw [← add_div] at hb
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb (by positivity))
    (by positivity)).trans ?_
  rw [mul_right_comm,mul_assoc (4:ℝ),← pow_add,← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith only [pow_le_pow_right₀ hu.cast_one (by decide : 200*2+400 ≤ 970)]

end Mott.Scene.Trial
