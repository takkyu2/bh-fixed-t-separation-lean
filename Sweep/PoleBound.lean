module

public import Sweep.PoleCoercive

/-! # Uniform upper bound after the renewal comparison -/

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


theorem uniform_answer (h : Season a p C m w j) (hp : P.paid n) (hs : P.spectrum p n)
    (hf : P.family C p n) {v₀ g : ℝ} (hr : P.reports v₀ g n i) :
    Sweep.I v₀ g i L / L ≤ workLimit j + 20 := by
  have hb := (P.reduce_bill hp i)
  rw [P.answer_bill n i] at hb
  have hw := P.work_limit h hp hs hf (P.reports_small hr)
  have he : 38/(L:ℝ) ≤ 38 := div_le_self (by norm_num) P.hi.mass.side
  linarith only [(le_abs_self _).trans (hr.1.trans (error_limit _)),
    (le_abs_self _).trans (hb.trans he),hw,P.mass_nn (P.sourceAt n i)]

end Mott.Scene.Trial
