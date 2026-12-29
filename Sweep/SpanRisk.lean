module

public import Sweep.SpanSize

/-! # Bounds on the error of the local graph test -/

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


theorem glitch_paid (ha : P.access C n) (hp : P.paid n)
    (h : Wide a C m w 5000000 t) (hj : j ≤ t) (hl : t^5000000 ≤ L) :
    (P.root n).event (P.glitch j t) ≤ 3/(t:ℝ)^950 := by
  have he : (1:ℝ) ≤ t := Nat.one_le_cast.mpr h.pos
  have hb := (Wide.from_room h.pos hl).trans (le_self_pow₀ P.hi.mass.side
    (by decide : 2 ≠ 0))
  exact (P.close_event (Wide.span_room h.base hj hl)
    (fun x => mismatch t x ∨ P.debris x)).trans ((mul_le_mul_of_nonneg_left
      (((P.root n).event_or _ _).trans
        (add_le_add (P.approximate h ha hp (Wide.cut_room h.pos hl))
          ((P.debris_simple hp).trans (div_le_div_of_nonneg_left (by norm_num)
            (by positivity) hb)))) (by positivity)).trans (Wide.glitch_budget h.base hj))

theorem search_paid (ha : P.access C n) (hp : P.paid n) (hq : P.A.t ≤ j)
    (h : Wide a C m w 5000000 t) (hj : j ≤ t) (hl : t^5000000 ≤ L) :
    (P.root n).event (searchFails j t) ≤ 5/(t:ℝ)^950 := by
  have he : (1:ℝ) ≤ t := Nat.one_le_cast.mpr h.pos
  have hb := (pow_le_pow_right₀ he (by decide : 950 ≤ 970)).trans
    ((Wide.from_room h.pos hl).trans (le_self_pow₀ P.hi.mass.side (by decide : 12 ≠ 0)))
  refine ((P.root n).event_mono ?_).trans (((P.root n).event_or _ _).trans
    ((add_le_add (P.glitch_paid ha hp h hj hl) ((P.exceptional_root hp).trans
      (div_le_div_of_nonneg_left (by norm_num) (by positivity) hb))).trans_eq ?_))
  · intro x _ hx
    by_cases hg : P.glitch j t x
    · exact .inl hg
    exact .inr fun he' => (P.accurate x hg).mp (P.linked_of_regular (P.hi.boxes.trans hq)
      (Wide.span_room h.base hj hl) x he') hx
  rw [← add_div]
  norm_num

end Mott.Scene.Trial
