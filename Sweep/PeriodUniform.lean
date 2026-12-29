module

public import Sweep.PeriodSeries

/-! # Uniform local approximation to the retained network without logarithmic loss -/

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

variable (h : Wide a C m w 5000000 j)


include h in
theorem down (ha : P.access C n) (hp : P.paid n) (hj : j ≤ P.A.t) :
    (P.root n).event (mismatch j) ≤ 1/(j:ℝ)^970 := by
  induction hj using Nat.decreasingInduction with
  | self =>
    have hc := P.hi.count
    rw [P.hi.cutoff] at hc
    exact (P.direct hp le_rfl hc).trans h.head
  | of_succ j hj ih =>
    refine ((P.root n).event_mono ?_).trans (((P.root n).event_or _ _).trans
      ((add_le_add (P.band h ha (Nat.le_of_succ_le hj)) (ih (h.increase (Nat.le_succ _)))).trans
        h.telescope))
    rintro x _ ⟨z,hz,he⟩
    by_cases h₁ : z ∈ lasting (route x.2) (j^8000) ∧ z ∉ lasting (route x.2) ((j+1)^8000)
    · exact .inl ⟨z,hz,h₁⟩
    refine .inr ⟨z,hz,fun he' => he (he'.trans ⟨fun hg => ?_,fun hg => ?_⟩)⟩
    · exact mem_lasting.mpr ((Nat.pow_le_pow_left (Nat.le_succ _) _).trans_lt (mem_lasting.mp hg))
    by_contra hb
    exact h₁ ⟨hg,hb⟩

include h in
theorem approximate (ha : P.access C n) (hp : P.paid n) (hj : j^1000 ≤ marks L) :
    (P.root n).event (mismatch j) ≤ 1/(j:ℝ)^970 := by
  rcases le_total j P.A.t with ht|ht
  · exact P.down h ha hp ht
  exact (P.direct hp ht hj).trans h.head

end Mott.Scene.Trial
