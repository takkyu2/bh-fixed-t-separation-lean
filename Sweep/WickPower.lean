module

public import Sweep.WickCurrent

/-! # A power bound on the surviving component at all intermediate scales -/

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

variable {d₀ b j h C : ℕ} [NeZero b] {i : Axis}
variable {t p D : ℕ}

open Patch
variable {k R : ℕ}


variable {e l : ℕ} {u v : Site L}


omit [NeZero L] [NeZero K] [DecidableEq τ] [Fintype τ] [NeZero b] in
include P in
theorem scale_price (hb : b ≤ L) (ht : t ≤ marks L) :
    (8*(marks L:ℝ)^5/(L:ℝ)^3) * ((b:ℝ)^2*t) ≤ 8 := by
  have hw : (marks L:ℝ)^6 ≤ L :=
    (pow_le_pow_right₀ P.hi.mass.one (by decide)).trans P.hi.mass.space
  rw [div_mul_eq_mul_div,div_le_iff₀ P.hi.mass.volume,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  rw [mul_left_comm,pow_succ (L:ℝ) 2]
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr hb) _)
    ((mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ht) (by positivity)).trans (by rw [← pow_succ]; exact hw))
    (by positivity) (by positivity)

theorem current_size_cost (hp : P.paid n) (hb : b ≤ L) (ht : t ≤ marks L) (i : Axis) :
    P.size b t (n:=n) (fun x => P.current i x - P.field i x) ≤ 8 := by
  rw [P.size_eq]
  exact (mul_le_mul_of_nonneg_right ((P.broad_sq _).trans (P.current_paid hp i))
    (by positivity)).trans (P.scale_price hb ht)

theorem current_power (hg : Regime a p C m w j) (hp : P.paid n) (hs : P.spectrum p n)
    (hf : P.family C p n) (ht : j ≤ t) (h₀ : t^5000000 ≤ b)
    (hb : b ≤ t^10000000) (hl : b ≤ L) (i : Axis) :
    P.size b t (n:=n) (P.current i) ≤ 2*uniformCost j + 2*8 := by
  have hu := hg.spectra.pos.trans_le ht
  have hw : t ≤ marks L := below_marks ((Nat.pow_le_pow_right hu
    (by decide : 2400 ≤ 5000000)).trans (h₀.trans hl))
  exact (P.size_triangle b t (P.current i) (P.field i)).trans
    (add_le_add (mul_le_mul_of_nonneg_left (P.uniform_power hg hp hs hf ht h₀ hb hl i)
      (by norm_num)) (mul_le_mul_of_nonneg_left (P.current_size_cost hp hl hw i) (by norm_num)))

end Mott.Scene.Trial
