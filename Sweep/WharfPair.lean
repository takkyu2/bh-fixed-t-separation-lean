module

public import Sweep.WharfGood

/-! # Producing the shared law from fixed-radius comparison of the canonical ensembles -/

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


omit [DecidableEq τ] in
theorem compare_records (P : Trial cal s r w a L K) (Q : Trial cal s r w a M K)
    (hl : width R ≤ L) (hm : width R ≤ M)
    (he : Wide a C m w 1 e) (hR : R ≤ e^6006)
    (h₁ : e^100000 ≤ L) (h₂ : e^100000 ≤ M)
    (D : Finset (Spatial.Survey R K n m)) :
    (P.root n).event (fun x => record hl x ∈ D) ≤
      (Q.root n).event (fun y => record hm y ∈ D) + 8/(e:ℝ)^1000 := by
  rw [view_iff hl D,view_iff hm D]
  exact P.transfer Q (view_decided D) he hR h₁ h₂

include hp hq in
theorem matching (ht : Wide a C m w 5000000 t) (hj : j ≤ t)
    (he : Wide a C m w 1 e) (hR : R ≤ e^6006)
    (hl : width R ≤ min L M) (h₁ : t^5000000 ≤ min L M) (h₂ : e^100000 ≤ min L M) :
    ∃ W : Weighted (Spatial.Survey R K n m),
      Nonempty (P.Viewer W j t) ∧ Nonempty (Q.Viewer W j t) ∧ 1-W.total ≤ matchRate t e := by
  have ⟨hl₁,hl₂⟩ := le_min_iff.mp hl
  have ⟨ha,hb⟩ := le_min_iff.mp h₁
  have ⟨hc,hd⟩ := le_min_iff.mp h₂
  obtain ⟨W,hp',hq',hw⟩ := panels (P.normal _) (hp.fail ht hj ha)
    (hq.fail ht hj hb) (compare_records P Q hl₁ hl₂ he hR hc hd)
  exact ⟨W,⟨⟨hl₁,hp'⟩⟩,⟨⟨hl₂,hq'⟩⟩,hw⟩

end Mott.Scene.Trial
