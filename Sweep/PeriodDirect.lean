module

public import Sweep.PeriodRaise

/-! # Rooted comparison of retention by a pin and a length test in a single box -/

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

set_option exponentiation.threshold 2500000
variable {B : Book τ L K n m (L^3) d} {π : Reel (L^3) n m}
open Spray Wind.Scale


variable {j k : ℕ} {u : Site L}


theorem probability (hpaid : P.paid n) (f : Test τ L K n m d) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ B π, B.Aligned π → B.preparedFor P.A.Q P.A.m P.A.r → (P.draw B).eval (f B π) ≤ b)
    (hu : ∀ B π y, f B π y ≤ 1) :
    (P.law n).eval (sample f) ≤ b+1/(L:ℝ)^12 := by
  refine P.budget hpaid f hb (by positivity) h ?_
  intro B π _ y
  have hL : (0:ℝ) < L := by exact_mod_cast NeZero.pos L
  refine (hu B π y).trans ?_
  rw [div_mul_eq_mul_div,one_mul,one_le_div (by positivity),show 12 = 3*4 by decide,
    pow_mul,← Nat.cast_pow]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr B.floor_min) _

def mismatch (j : ℕ) (x : Root τ L K n m d) :=
  ∃ z, x.2.book.floorSite z = x.1 ∧
    ¬ (z ∈ active x.2 ↔ z ∈ lasting (route x.2) (j^8000))

theorem direct (hpaid : P.paid n) (hj : P.A.t ≤ j) (hu : j^1000 ≤ marks L) :
    (P.root n).event (mismatch j) ≤ 2/(j:ℝ)^979 := by
  rw [Weighted.event_flag,root,rooted,Weighted.paired_eval]
  refine (unif (Site L)).eval_upper (unif_total _) fun u _ => ?_
  refine (P.probability hpaid (wrong j u) (b := 1/(j:ℝ)^979) (by positivity)
    (fun _ _ hπ h => P.wrong_le hπ h hj hu u) ?_).trans ?_
  · intro B π y
    unfold wrong flag
    split <;> norm_num
  have hh := P.resize hj hu
  have h₁ : (j:ℝ)^979 ≤ L := by exact_mod_cast hh.room_for (by decide : 979 ≤ 100000)
  have h₂ := h₁.trans (le_self_pow₀ hh.mass.side (by decide : 12 ≠ 0))
  have hp : (0:ℝ) < j := hh.rpos
  convert add_le_add (le_refl (1/(j:ℝ)^979)) (one_div_le_one_div_of_le
    (by positivity) h₂) using 1
  ring

end Mott.Scene.Trial
