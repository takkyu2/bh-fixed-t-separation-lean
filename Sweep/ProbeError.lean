module

public import Sweep.ProbeEmpty

/-! # Splitting the physical comparison error into wiring and independent probing -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Wind.Resolvent
set_option synthInstance.maxSize 512

variable {α : Type} [Fintype α] {f g : Perm α} {x y z a b : α}
  {B P C : Finset α} {q d : α → ℝ}

variable {ι : Type} [Fintype ι] [DecidableEq ι] (D : Switches ι α)
  {i : ι} {c : Toss ι}


open Spray Sweep.Chain
variable {η δ : ℝ} {Q J m F L : ℕ} {s : α → Site L}

theorem probe_error (he : 0 < η) (hu : η ≤ 1/2)
    (G : Toss ι → Prop) (hg : (fair ι).law.event (fun c => ¬G c) ≤ δ)
    (hh : ∀ c, G c → ∀ P, briefAt D (mesh (D.run c) P) c F →
      ¬outlier D η s Q m c (mesh (D.run c) P)) :
    exceptionRate D (uniformPins α he hu) η s Q m ≤
      δ + Fintype.card α * Real.exp (-η*F) := by
  let S := uniformPins α he hu
  let bad := fun a : Toss ι × Toss α => ¬G a.1
  let missed := fun a : Toss ι × Toss α => ¬briefAt D (kept D a) a.1 F
  refine le_trans ((blend ι S).event_mono ?_) (((blend ι S).event_or bad missed).trans
    (add_le_add ?_ ?_))
  · intro a _ ha
    by_cases h : G a.1
    · exact Or.inr fun hf => hh a.1 h (marks a.2) hf ha
    exact .inl h
  · rw [Weighted.event_flag,blend,Weighted.paired_eval]
    simpa only [bad,Weighted.eval_const,S.total,mul_one] using! hg
  rw [Weighted.event_flag,blend,Weighted.paired_eval]
  refine (fair ι).law.eval_upper (Coins.total _) fun c _ => ?_
  exact no_long_miss D S (fun _ => rfl) he (by linarith) c F

def errorCost (η : ℝ) (N : ℕ) :=
  (N * (2 * (1/η + 1) + 1) + 2 * (N * (1/η + 1))^2) * (N * η + 1)

theorem error_nonneg (he : 0 < η) (N : ℕ) : 0 ≤ errorCost η N := by
  unfold errorCost; positivity

theorem loss_cap (he : 0 < η) (hu : η ≤ 1/2) (s : α → Site L) (Q m : ℕ) :
    failureLoss D (uniformPins α he hu) η s Q m ≤ errorCost η (Fintype.card α) := by
  let S := uniformPins α he hu
  have h : overhead S = Fintype.card α * η + 1 := by
    simp [overhead,S,uniformPins]
  unfold failureLoss errorCost worst
  rw [card_univ]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  split
  · refine le_trans ((blend ι S).event_le _) ?_
    have ht : (blend ι S).total = 1 := by
      simpa [Weighted.eval_const] using blend_const S ι 1
    rw [ht]
    exact le_add_of_nonneg_left (by positivity)
  exact h.le

end Mott.Wind.Resolvent
