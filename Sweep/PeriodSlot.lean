module

public import Sweep.PeriodScale

/-! # A slot is retained precisely on a long cycle up to a small probability -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Spatial.Bands.Input
set_option synthInstance.maxSize 512

open Wind Wind.Resolvent Wind.Scale Patch Sweep.Chain
set_option exponentiation.threshold 2500000
variable {L t a b p j m n Q N D : ℕ} {A : Bands} {R β : ℝ}
variable (h : A.Input L D)
include h


variable {X ι : Type} [Fintype X] [Fintype ι] [DecidableEq ι]
  {s : X → Site L} {g : Axis → X → ℝ} {E : Switches ι X} {η : ℝ} {F : ℕ}


theorem slot_fee [NeZero L] (hb : E.Built) (hf : Embedded E s g) (hq : Crowded s A.Q)
    (hd : η ≤ A.r)
    (ho : Bound ((L:ℝ)^12) (((L:ℝ)^12)^18 * tileRisk E η s A.Q A.m F) 0) (x : X) :
    (blend ι (uniformPins X h.fits.small h.fits.upper)).event (fun a =>
      ¬ (x ∈ kept E a ↔ x ∈ lasting (E.run a.1) (A.t^8000))) ≤ 1/(A.t:ℝ)^980 := by
  let S := uniformPins X h.fits.small h.fits.upper
  let W := blend ι S
  let J := fun a : Toss ι × Toss X => x ∈ kept E a ∧ x ∉ lasting (E.run a.1) (A.t^8000)
  let I := fun a : Toss ι × Toss X => ¬ (x ∈ kept E a ↔ x ∈ lasting (E.run a.1) A.long)
  refine le_trans (b := W.event fun a => J a ∨ I a) (W.event_mono ?_) ?_
  · intro a _ he
    by_cases hh : x ∈ kept E a
    · exact .inl ⟨hh, fun hn => he (iff_of_true hh hn)⟩
    refine .inr (fun hu => hh (hu.mpr ?_))
    by_contra hx
    exact he (iff_of_false hh (fun hn => hx (mem_lasting.mpr
      ((h.long_small.trans (h.bounded (by decide : 6004 ≤ 8000))).trans_lt
        (mem_lasting.mp hn)))))
  refine (W.event_or J I).trans ((add_le_add ?_
    (cutoff_paid E hb hf hq h.fits.period h.fits.step h.steps h.fits.period_le
      h.fits.small h.fits.upper x F)).trans (h.cut_fee hd ho))
  unfold W J
  rw [Weighted.event_flag,Resolvent.blend,Weighted.paired_eval,← Nat.cast_pow]
  refine (fair ι).law.eval_upper (Coins.total _) fun c _ => ?_
  exact short_marked S (fun _ => rfl) (E.run c) x _

end Mott.Spatial.Bands.Input
