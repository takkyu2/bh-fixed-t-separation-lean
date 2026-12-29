module

public import Sweep.ViewerPrice

/-! # Clipped energy comparison for two finite canonical boxes at the same mesh -/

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


def discountRate (J L : ℕ) := (workLimit J + stressLimit J)/(L:ℝ)

def surfaceRate (J k L M : ℕ) (T : ℝ) :=
  faceUnit J (stressLimit J)*T/↑(2^k:ℕ) + 2*T*(discountRate J L + discountRate J M)

theorem surface_nn (J k L M : ℕ) (ht : 0 ≤ T) : 0 ≤ surfaceRate J k L M T := by
  have hc := zero_le_one.trans (stressLimit_one J)
  have := faceUnit_nn J hc
  have := workLimit_nn J
  unfold surfaceRate discountRate
  positivity

include hr hp hq in
theorem surface (hR : 3*j ≤ R) (hk : 100*2^k ≤ j)
    (ht : 0 ≤ T) (hu : separation 0 u ≤ 3*2^k) :
    (areaLaw (2^k) u).eval (fun v => A.pairs.eval (fun z => (A.diffView B i z).localCost T v)) ≤
      surfaceRate J k L M T := by
  have h₀ := stressLimit_one J
  have hk' : 1 ≤ 2^k := one_le_pow₀ (by decide)
  refine canvas_bound (A:=A.diffView B i) (I:=A.tiers) (j:=J) P.side ht
    (zero_le_one.trans h₀) (A.fits (by omega))
    (fun z _ => A.sound B i z) (fun d' z hz => A.starts B hz i d') A.doubles
    (fun d' _ h => A.price B hr hp hq hR hk d' h) ?_ ?_ ?_ hu
  · exact fun _ hv => A.spread_cost B hr (hv.trans (by omega)) hp.stress hq.stress h₀
  · exact fun _ hv => A.height_cost B hr hv (by omega) hp.stress hq.stress h₀
  · exact fun _ hv => A.debt_cost B hr (by omega) hp.stress hp.cost hq.stress hq.cost

end Mott.Scene.Trial.Viewer
