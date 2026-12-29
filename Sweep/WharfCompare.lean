module

public import Sweep.WharfRead

/-! # Comparison at every pair of scales with small combined score increment -/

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


include hp hq in
theorem score_comparison
    (hh : 0 < h) (hd : 0 < δ) (hT : 0 < T) (hc : 0 < c) (hη : 0 < η)
    (hw : width (Spatial.reach (2^l) h) ≤ 2^k) (hk : 100*2^k ≤ j)
    (ht : Wide a C m w 5000000 t) (hj : j ≤ t)
    (hs : 2*slopeCap (stressLimit J) η * badRate t ≤ η)
    (hr : j+t^8000+5 ≤ R) (hR : 3*j ≤ R)
    (he : Wide a C m w 1 e) (h₀ : R ≤ e^6006) (hW : matchRate t e ≤ ε)
    (ho : o ≤ D) (h₁ : 9*2^k + R + 3*blockSize q ≤ D)
    (hD : width D ≤ min L M) (ha : t^5000000 ≤ min L M) (hb : e^100000 ≤ min L M)
    (hQ : cubeReady m o q (min L M) w (slopeCap (stressLimit J) η) η)
    (hf : comparisonRisk J k l h q L M δ T η ≤ ε)
    (hi : P.combined Q n i J η D - P.combined Q n i J η o ≤ η^2) :
    |Sweep.I v₀ g i L/L - Sweep.I v₀ g i M/M| ≤ Viewer.comparisonRate J l h L M δ c ε := by
  have h₃ : R ≤ D := by omega
  obtain ⟨W,⟨A⟩,⟨B⟩,hW'⟩ := matching hp hq ht hj he h₀ ((width_le h₃).trans hD) ha hb
  obtain ⟨hP,hQ'⟩ := combined_split hD ho hi
  have ⟨hL,hM⟩ := le_min_iff.mp hD
  have ⟨hl,hm⟩ := le_min_iff.mp ha
  exact A.result B hr hp hq hR hk hw hh hd hT hc (anchor_nn J k q hη)
    (hp.anchor A ht hj hl hη hL ho h₁ (ready_extend hQ (min_le_left _ _)) hs hP)
    (hq.anchor B ht hj hm hη hM ho h₁ (ready_extend hQ (min_le_right _ _)) hs hQ')
    (hW'.trans hW) hf

end Mott.Scene.Trial
