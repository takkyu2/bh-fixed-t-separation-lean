module

public import Sweep.PeriodFull

/-! # One sequence of clocks suffices for the box and every smaller auxiliary torus -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Profile.Setup
set_option synthInstance.maxSize 512

open BoxGrid Chime Atlas Schedule Marked
open Wind Wind.Resolvent Sweep.FilmEnergy
variable {v G : ℝ} (B : Setup v G)
include B
set_option exponentiation.threshold 200000


open Scene

def existsAt (a b C : ℕ) :=
  3 ≤ C ∧ ∀ (L : ℕ) [NeZero L], C ≤ L → ∀ (K : ℕ) [NeZero K], L^3 ≤ K →
    ∃ P : B.Trials a L K, ∀ᶠ n in atTop, P.paid n ∧ P.spectrum b n

theorem supply : ∃ a b C : ℕ, B.existsAt a b C := by
  obtain ⟨a,ha⟩ := B.trials
  obtain ⟨b,hb⟩ := B.infrared
  obtain ⟨C,hC⟩ := eventually_atTop.1 (ha.and (hb.and (eventually_ge_atTop 3)))
  refine ⟨a,b,C,(hC C le_rfl).2.2,?_⟩
  intro L instL hL K instK hK
  obtain ⟨P,hP⟩ := (hC L hL).1 K hK
  exact ⟨P,hP.and (B.power P fun t ht hu R h₁ h₂ => (hC L hL).2.1 t ht hu R h₁ h₂ K hK)⟩

theorem common {a b C L K : ℕ} [NeZero K] (h : B.existsAt a b C)
    (P : B.Trials a L K) : ∀ᶠ n in atTop, P.family C b n := by
  let E (n : ℕ) (M : Fin (L+1)) := ∀ [NeZero M.val], C ≤ M.val →
    ∃ T : B.Trials a M.val K, T.paid n ∧ T.spectrum b n
  have ha : ∀ᶠ n in atTop, ∀ M, E n M := by
    refine eventually_all.mpr ?_
    intro M
    by_cases hM : C ≤ M.val
    · let : NeZero M.val := ⟨by have := h.1; omega⟩
      obtain ⟨T,hT⟩ := h.2 M.val hM K
        ((Nat.pow_le_pow_left (Nat.le_of_lt_succ M.isLt) _).trans P.capacity)
      filter_upwards [hT] with n hn
      exact fun _ => ⟨T,hn⟩
    refine Eventually.of_forall ?_
    intro n inst h₀
    exact (hM h₀).elim
  filter_upwards [ha] with n hn
  intro M instM hM hL
  exact hn ⟨M,Nat.lt_succ_of_le hL⟩ hM

end Mott.Profile.Setup
