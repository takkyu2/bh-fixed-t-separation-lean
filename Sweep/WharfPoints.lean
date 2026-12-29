module

public import Sweep.WharfPair

/-! # One bounded increasing score for a pair of trial boxes -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Scene.Trial
set_option synthInstance.maxSize 512


open Wind Wind.Resolvent Wind.Full Spatial Sweep.Chain Sweep.FilmEnergy
variable {τ : Type} {L M K n m d a : ℕ} [NeZero K] [NeZero L] [NeZero M]
  [Fintype τ] [DecidableEq τ] {s r w : ℝ} {cal : Calendar τ m d}


open Patch Weighted
set_option exponentiation.threshold 250000000000
variable {P : Trial cal s r w a L K} {Q : Trial cal s r w a M K}
  {R j k t b l : ℕ} {i : Axis} {hl : width R ≤ L} {hm : width R ≤ M}
  {x : Root τ L K n m d} {y : Root τ M K n m d} {u v : Site L}

variable {p C J : ℕ} {v₀ g : ℝ}

variable (hp : P.audited p C J v₀ g n i) (hq : Q.audited p C J v₀ g n i)
  {q D e o : ℕ} {δ η ε c T ξ : ℝ}

open Spatial.Bands
variable {h : ℕ}


def recordScore (P : Trial cal s r w a L K) (n : ℕ) (i : Axis) (J : ℕ) (η : ℝ) (o : ℕ) :=
  P.points (slopeCap (stressLimit J) η) (P.baseValue (P.answer n i)) o

def combined (P : Trial cal s r w a L K) (Q : Trial cal s r w a M K)
    (n : ℕ) (i : Axis) (J : ℕ) (η : ℝ) (o : ℕ) :=
  P.recordScore n i J η o + Q.recordScore n i J η o

theorem combined_range (P : Trial cal s r w a L K) (Q : Trial cal s r w a M K)
    (n : ℕ) (i : Axis) (J : ℕ) (hη : 0 < η) (o : ℕ) :
    P.combined Q n i J η o ∈ Set.Icc 0 (6*(slopeCap (stressLimit J) η)^2) := by
  have hb := slopeCap_nn (zero_le_one.trans (stressLimit_one J)) hη
  have h₁ := P.points_range (P.baseValue (P.answer n i)) hb o
  have h₂ := Q.points_range (Q.baseValue (Q.answer n i)) hb o
  exact ⟨add_nonneg h₁.1 h₂.1,(add_le_add h₁.2 h₂.2).trans_eq (by ring)⟩

theorem combined_split (hD : width D ≤ min L M) (ho : o ≤ D)
    (he : P.combined Q n i J η D - P.combined Q n i J η o ≤ η^2) :
    P.recordScore n i J η D - P.recordScore n i J η o ≤ η^2 ∧
    Q.recordScore n i J η D - Q.recordScore n i J η o ≤ η^2 := by
  have h₁ : P.recordScore n i J η o ≤ P.recordScore n i J η D :=
    P.points_mono _ _ (le_min_iff.mp hD).1 ho
  have h₂ : Q.recordScore n i J η o ≤ Q.recordScore n i J η D :=
    Q.points_mono _ _ (le_min_iff.mp hD).2 ho
  unfold combined at he
  constructor <;> linarith only [h₁,h₂,he]

def anchorRate (J k q : ℕ) (η : ℝ) :=
  ((9*2^k:ℕ):ℝ)*(5*η) + 6*blockSize q*(2*(2+stressLimit J))

theorem anchor_nn (J k q : ℕ) (hη : 0 < η) : 0 ≤ anchorRate J k q η := by
  have := zero_le_one.trans (stressLimit_one J)
  unfold anchorRate
  positivity

end Mott.Scene.Trial
