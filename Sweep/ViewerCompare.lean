module

public import Sweep.ViewerToll

/-! # Comparison of physical winding intensities after conditioning on a common record -/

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

variable (hr : j+t^8000+5 ≤ R) (hx : l₀ ∈ A.pairs.dom)

variable {p C J : ℕ} {v₀ g : ℝ}
  (hp : P.audited p C J v₀ g n i) (hq : Q.audited p C J v₀ g n i)

variable {q : ↥(P.bulk l₀.2.2)} {h : ℕ}


include hq in
theorem physical (hl : 2^l ≤ M) (hc : 0 < c) (he : 1-W.total ≤ ε) (u : Site L) :
    |Sweep.I v₀ g i M/M - A.pairs.eval (A.via B (Q.revenue n i (2^l)) u)| ≤
      fineRate J M + broadRate J l + losses (2^l) (stressLimit J) c ε := by
  let v := mirror A.hd B.hd u
  refine (abs_sub_le _ ((Q.root n).eval (Q.revenue n i (2^l) v)) _).trans
    (add_le_add (hq.wind hl v) ?_)
  unfold via
  rw [A.recover (B.read _)]
  exact Q.revenue_match B.panel hq.stress hc hl v he

def residueRate (J l : ℕ) :=
  2*broadRate J l + 2*scaleFee J l (stressLimit J)
def comparisonRate (J l h L M : ℕ) (δ c ε : ℝ) :=
  fineRate J L + fineRate J M + residueRate J l +
    4*losses (2^l) (stressLimit J) c ε + h*travel (2^l) h δ

include hr hp hq in
theorem comparison (hR : 3*j ≤ R) (hu : separation 0 u + 9*2^l ≤ j)
    (hv : separation 0 u + h ≤ j) (hc : 0 < c) (hd : 0 ≤ δ) (hw : 1-W.total ≤ ε)
    (he : A.pairs.event (fun z =>
      ¬(A.diffView B i z).clean (A.sizes z) u (2^l) h δ T) ≤ ε) :
    |Sweep.I v₀ g i L/L - Sweep.I v₀ g i M/M| ≤ comparisonRate J l h L M δ c ε := by
  have hl : 2^l ≤ R := by omega
  have h₁ := A.physical A hp (A.fits hl) hc hw u
  have h₂ := A.physical B hq (B.fits hl) hc hw u
  have h₃ := A.gap_mean B hr hp hq hR hu hv hc hd he
  unfold gapAt at h₃
  rw [eval_sub] at h₃
  rw [abs_le] at h₁ h₂ h₃
  rw [comparisonRate,residueRate,abs_le]
  constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2,h₃.1,h₃.2]

end Mott.Scene.Trial.Viewer
