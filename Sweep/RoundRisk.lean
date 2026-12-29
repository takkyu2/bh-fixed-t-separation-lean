module

public import Sweep.RoundMany

/-! # Probability budget for the simultaneous prefix contact estimates -/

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


variable {d : Toss ι} {U : Finset α}

open Sweep.Chain
variable {L Q m : ℕ} [NeZero L] {s : α → Site L} {u : α → ℝ}

open Sweep.Current Sweep.Bose
variable {q₃ : Axis → α → ℝ} {R δ : ℝ} {j : Axis}

variable {ρ : ℝ} {F : ℕ}

variable {κ : ℝ}

open Spray
variable (S : Spray α) {J N t k n : ℕ} {r η : ℝ}

open TestSet
open Mott.Marks
variable {l : ℕ} {A T V : Finset α}




def roundSafe (s : α → Site L) (Q m k : ℕ) (R δ : ℝ) (c : Toss ι) (U : Finset α) :=
  covered D L Q U c ∧ openings D s Q m k U c ∧
  (#U:ℝ) ≤ δ ∧ touchNoise D s Q m U c ≤ R^2

def roundRisk (η r : ℝ) (s : α → Site L) (Q m F k : ℕ) (R δ : ℝ) :=
  coverRisk D η s Q m F + (Fintype.card α:ℝ)^2 * Real.exp (-r*k) +
    Real.exp (2*r*Fintype.card α-δ) + gapCost L Q * Fintype.card α / R^2

theorem noise_rate (hb : D.Built) (s : α → Site L) (Q m : ℕ) (hR : 0 < R) :
    (blend ι S).event (fun a => R^2 < touchNoise D s Q m (marks a.2) a.1) ≤
      gapCost L Q * Fintype.card α / R^2 := by
  rw [le_div_iff₀ (by positivity),mul_comm]
  refine ((blend ι S).markov (f := fun a => touchNoise D s Q m (marks a.2) a.1)
    (fun _ _ => touchNoise_pos _ _ _ _ _ _) (fun _ _ h => h.le)).trans ?_
  rw [blend_reverse]
  exact S.law.eval_upper S.total fun y _ => touch_noise D hb s Q m (marks y)

theorem round_rate (hb : D.Built) (hr : ∀ z, S.p z = r) (he : 0 < η)
    (hp : η ≤ r) (hu : r ≤ 1/2) (hR : 0 < R) (δ : ℝ)
    (s : α → Site L) (Q m F k : ℕ) :
    (blend ι S).event (fun a => ¬roundSafe D s Q m k R δ a.1 (marks a.2)) ≤
      roundRisk D η r s Q m F k R δ := by
  let T := blend ι S
  let E (a : Toss ι × Toss α) := ¬covered D L Q (marks a.2) a.1 ∨
    ¬openings D s Q m F (marks a.2) a.1
  let A (a : Toss ι × Toss α) := ¬ordinary (D.run a.1) (marks a.2) k
  let B (a : Toss ι × Toss α) := δ < (#(marks a.2):ℝ)
  let C (a : Toss ι × Toss α) := R^2 < touchNoise D s Q m (marks a.2) a.1
  have ha : T.event A ≤ (Fintype.card α:ℝ)^2 * Real.exp (-r*k) := by
    rw [Weighted.event_flag]
    unfold T blend
    rw [Weighted.paired_eval]
    exact (fair ι).law.eval_upper (fair ι).total fun c _ =>
      long_interval S hr (he.trans_le hp) hu (D.run c) k
  refine (T.event_mono ?_).trans ((T.event_or (fun a => (E a ∨ A a) ∨ B a) C).trans
    (add_le_add ((T.event_or (fun a => E a ∨ A a) B).trans
      (add_le_add ((T.event_or E A).trans (add_le_add (cover_rate D S hr he hp hu s Q m F) ha))
        (blended_many S hr δ))) (noise_rate D S hb s Q m hR)))
  intro a _ h
  by_contra hh
  obtain ⟨hh,hc⟩ := not_or.mp hh
  obtain ⟨hh,hb'⟩ := not_or.mp hh
  obtain ⟨hh,ha'⟩ := not_or.mp hh
  obtain ⟨he',hf⟩ := not_or.mp hh
  exact h ⟨not_not.mp he',⟨not_not.mp ha',(not_not.mp hf).2⟩,le_of_not_gt hb',le_of_not_gt hc⟩

end Mott.Wind.Resolvent
