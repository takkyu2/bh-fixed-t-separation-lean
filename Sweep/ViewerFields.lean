module

public import Sweep.ViewerMean

/-! # The two conditional potentials in the same finite set of slot coordinates -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Scene.Trial.Viewer
set_option synthInstance.maxSize 512


open Wind Wind.Resolvent Wind.Full Spatial Sweep.Chain Sweep.FilmEnergy
variable {τ : Type} {L M K n m d a : ℕ} [NeZero K] [NeZero L] [NeZero M]
  [Fintype τ] [DecidableEq τ] {s r w : ℝ} {cal : Calendar τ m d}


open Patch Weighted
set_option exponentiation.threshold 250000000000
variable {P : Trial cal s r w a L K} {Q : Trial cal s r w a M K}
  {R j k t b l : ℕ} {i : Axis} {hl : width R ≤ L} {hm : width R ≤ M}
  {x : Root τ L K n m d} {y : Root τ M K n m d} {u v : Site L}

variable {W : Weighted (Spatial.Survey R K n m)}

variable (A : Viewer P W j t) (B : Viewer Q W j t)
  {z : Spatial.Survey R K n m} {l₀ : SampleAt τ L K n m d R} {c e ε δ T : ℝ}


def slotView (i : Axis) (l₀ : SampleAt τ L K n m d R) :=
  columnMean (B.samples l₀.1) (P.bring Q A.hd B.hd j t l₀.2 i)

def spaceView (i : Axis) (l₀ : SampleAt τ L K n m d R) (u : Site L) :=
  B.read (Q.rise n i (mirror A.hd B.hd u)) l₀.1

def diffView (i : Axis) (l₀ : SampleAt τ L K n m d R) : Canvas L where
  X := ↥(P.bulk l₀.2.2)
  finite := inferInstance
  K := P.network l₀.2.2
  s := P.site l₀.2.2
  q := P.drive l₀.2.2
  V := A.slotView A i l₀ - A.slotView B i l₀
  F u := A.spaceView A i l₀ u - A.spaceView B i l₀ u
  o := l₀.2.1

def tiers (_A : Viewer P W j t) (i : Axis) (l : ℕ) (l₀ : SampleAt τ L K n m d R) (u : Site L) :=
  P.currentAt i l (slid u l₀.2)

def sizes (_A : Viewer P W j t) (l₀ : SampleAt τ L K n m d R) :=
  P.sizeMap l₀.2.2

theorem sound (i : Axis) (l₀ : SampleAt τ L K n m d R) :
    (A.diffView B i l₀).sound :=
  ⟨P.markov _,P.network_cubic _,P.drive_bound _⟩

theorem routes (hx : l₀ ∈ A.pairs.dom) (i : Axis) :
    Spatial.routes (A.diffView B i l₀).K (A.diffView B i l₀).s (A.sizes l₀) :=
  P.charts _ (A.includes hx).2.1.1

theorem starts (hx : l₀ ∈ A.pairs.dom) (i i' : Axis) :
    A.tiers i' 0 l₀ = (A.diffView B i l₀).line i' := by
  funext u
  rw [tiers,currentAt,pow_zero,broad_one,P.line_at (A.includes hx).2.1.1]
  rfl

theorem doubles (i : Axis) (l : ℕ) : A.tiers i (l+1) = widen (2^l) (A.tiers i l) := by
  funext z u
  unfold tiers currentAt widen
  rw [pow_succ',broad_double]
  exact eval_congr _ fun _ _ => by simp only [slid,add_assoc]

end Mott.Scene.Trial.Viewer
