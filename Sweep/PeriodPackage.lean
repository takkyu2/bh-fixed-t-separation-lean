module

public import Sweep.PeriodMoment

/-! # A common time mesh and list of comparison volumes -/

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


def spectrum (b n : ℕ) :=
  ∀ t : ℕ, (Nat.log 2 L)^b ≤ t → t^1000 ≤ marks L →
    ∀ R : ℕ, t^100000 ≤ R → R ≤ L →
      (P.law n).eval (low R) / (L:ℝ)^3 * t ≤ (Nat.log 2 L:ℝ)^b

def family (_P : Trial cal s r w a L K) (C b n : ℕ) :=
  ∀ (M : ℕ) [NeZero M], C ≤ M → M ≤ L →
    ∃ T : Trial cal s r w a M K, T.paid n ∧ T.spectrum b n

variable {b : ℕ}

omit [NeZero L] in
theorem access_of_family (hf : P.family C b n) : P.access C n := by
  intro M i hM hL
  obtain ⟨T,hT,_⟩ := hf M hM hL
  exact ⟨T,hT⟩

theorem load_moment (ha : P.access C n) (k : ℕ) (h : Wide a C m w ((k+2)*100000) j) :
    (P.root n).eval (fun x => (P.load x:ℝ)^k) ≤ Weighted.tailCap j k 10 :=
  (P.root n).layers (P.normal _) _ h.pos
    (show k+2 ≤ (k+2)*1000 by omega) (by norm_num)
    (fun _ hj => P.load_tail ha (by omega) (h.increase hj))

end Mott.Scene.Trial
