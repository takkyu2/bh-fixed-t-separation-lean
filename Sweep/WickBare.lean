module

public import Sweep.WickSeason

/-! # Unweighted dyadic estimate including finitely many microscopic levels -/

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

variable (h : Season a p C m w j) (hp : P.paid n) (hs : P.spectrum p n) (hf : P.family C p n)


theorem current_sq (ha : P.access C n) (hr : Wide a C m w 400000 j) (i : Axis) :
    (P.root n).eval (fun x => (P.current i x)^2) ≤ Weighted.tailCap j 2 10 := by
  refine ((P.root n).eval_mono ?_).trans (P.load_moment ha 2 hr)
  intro x _
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (P.current_size i x) _

include h hp hs hf in
theorem bare (hl : 2^l ≤ L) (i : Axis) :
    (P.root n).eval (fun x => (broad (2^l) (P.current i) x)^2) *
      (((2^l:ℕ):ℝ)^2 * (horizon j l:ℝ)^4) ≤ bareCost j := by
  have hh := level_lower h.two l
  unfold bareCost
  rcases le_total j (levelGain l) with hu|hu
  · refine le_add_of_le_of_nonneg ?_ (mul_nonneg (cap_pos _ _) (by positivity))
    have ht : j ≤ (levelGain l)^4 := hu.trans (Nat.le_self_pow (by decide) _)
    have h₀ : ((levelGain l)^4)^5000000 ≤ 2^l := by rw [← pow_mul]; exact level_upper _
    rw [horizon,max_eq_right hu] at hh ⊢
    have hb : 2^l ≤ ((levelGain l)^4)^10000000 := by rw [← pow_mul]; exact hh
    have he := P.current_power h.base hp hs hf ht h₀ hb hl i
    rw [P.size_eq,Nat.cast_pow (levelGain l)] at he
    exact he
  rw [horizon,max_eq_left hu] at hh ⊢
  refine le_add_of_nonneg_of_le (add_nonneg (mul_nonneg (by norm_num) (uniform_pos j))
    (by norm_num)) ?_
  have he : ((2^l:ℕ):ℝ)^2*(j:ℝ)^4 ≤ (j:ℝ)^80000004 := by
    exact_mod_cast (Nat.mul_le_mul_right (j^4) (Nat.pow_le_pow_left hh 2)).trans_eq
      (by rw [← pow_mul,← pow_add] : (j^40000000)^2*j^4 = j^80000004)
  exact mul_le_mul ((P.broad_sq _).trans
    (P.current_sq (P.access_of_family hf) h.base.second i)) he (by positivity) (cap_pos _ _)

end Mott.Scene.Trial
