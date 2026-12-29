module

public import Sweep.GustPair

/-! # Uniform first moments for a corrector and its spatial representative -/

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

variable (U : P.Potential n)

variable {b₀ c z : ℝ} {y : Root τ L K n m d}


def stressLimit (j : ℕ) :=
  1 + Weighted.tailCap j 8 10 + pathMoment j 4 + pathPrice * (4*workLimit j)

theorem stressLimit_one (j : ℕ) : 1 ≤ stressLimit j :=
  ((le_add_of_nonneg_right (cap_pos _ _)).trans (le_add_of_nonneg_right
    (pathMoment_nn _ _))).trans (le_add_of_nonneg_right (mul_nonneg pathPrice_pos
      (mul_nonneg (by norm_num) (workLimit_nn _))))

theorem stress_bound (h : Season a p C m w j) (hp : P.paid n) (hs : P.spectrum p n)
    (hf : P.family C p n) (hd : P.driftBill n i ≤ 1) :
    (P.root n).eval (P.stress (P.answer n i)) ≤ stressLimit j := by
  have ha := P.access_of_family hf
  have hh := (P.answer_control i n).2.trans
    (mul_le_mul_of_nonneg_left (P.work_limit h hp hs hf hd) (by norm_num))
  unfold stress
  simp only [Weighted.eval_add,Weighted.const_eval _ (P.normal _),stressLimit]
  exact add_le_add (add_le_add (add_le_add le_rfl
    (P.load_moment ha 8 (h.heavy.reduce_power (by decide))))
    (P.weight_moment ha hp 4 (h.heavy.reduce_power (by decide))))
    ((P.budgetAt_sum _).trans (mul_le_mul_of_nonneg_left hh pathPrice_pos))

theorem row_stress (y : Root τ L K n m d) :
    (P.load y:ℝ) ≤ P.stress U y := by
  obtain h|h := le_total (P.load y:ℝ) 1
  · exact h.trans (P.stress_one U y)
  exact (le_self_pow₀ h (by decide : 8 ≠ 0)).trans (P.count_stress U y)

theorem mean_incline (he : (P.root n).eval (P.stress U) ≤ c) :
    (P.root n).eval (P.incline U) ≤ 2+c := by
  refine ((P.root n).eval_mono (fun y _ => P.incline_cap U zero_lt_one y)).trans ?_
  simp only [div_one,one_pow,Weighted.eval_add,Weighted.const_eval _ (P.normal _)]
  linarith only [he]

theorem mean_north (he : (P.root n).eval (P.stress U) ≤ c) (i : Axis) :
    (P.root n).eval (fun x => |north (P.baseValue U) i x|) ≤ 2*(2+c) := by
  refine ((P.root n).eval_mono fun y _ => P.north_incline U i y).trans ?_
  rw [Weighted.eval_add,P.slide_eval,two_mul]
  exact add_le_add (P.mean_incline U he) (P.mean_incline U he)

end Mott.Scene.Trial
