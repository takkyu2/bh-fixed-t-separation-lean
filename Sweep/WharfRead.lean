module

public import Sweep.WharfPoints

/-! # A small increase of score gives a sublinear conditional displacement -/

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


include hp in
theorem audited.anchor {W : Weighted (Spatial.Survey R K n m)} (A : P.Viewer W j t)
    (ht : Wide a C m w 5000000 t) (hj : j ≤ t) (hl : t^5000000 ≤ L)
    (hη : 0 < η) (hD : width D ≤ L) (ho : o ≤ D)
    (h₁ : 9*2^k + R + 3*blockSize q ≤ D)
    (hQ : cubeReady m o q L w (slopeCap (stressLimit J) η) η)
    (hs : 2*slopeCap (stressLimit J) η * badRate t ≤ η)
    (h₂ : P.recordScore n i J η D - P.recordScore n i J η o ≤ η^2) :
    A.anchorTest i k (anchorRate J k q η) :=
  fun _ hu => P.read_price (P.answer n i) A.panel (hp.fail ht hj hl)
    (zero_le_one.trans (stressLimit_one J)) hp.stress hη hD ho h₁ hQ hs h₂ hu

omit [NeZero L] [NeZero M] in
theorem ready_extend (hQ : cubeReady m o q L w c η) (hl : L ≤ M) :
    cubeReady m o q M w c η :=
  ⟨hQ.1,hQ.2.1,hQ.2.2.1,hQ.2.2.2.1,hQ.2.2.2.2.1.trans hl,hQ.2.2.2.2.2⟩

def comparisonRisk (J k l h q L M : ℕ) (δ T η : ℝ) :=
  Spatial.risk (2^l) h δ T (stressLimit J) (2*anchorRate J k q η)
    (Viewer.surfaceRate J k L M T)

end Mott.Scene.Trial
