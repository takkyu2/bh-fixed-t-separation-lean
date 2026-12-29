module

public import Sweep.TetherReplay

/-! # Matching the actual bulk by a finite test on a large disk -/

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


def clearAt (P : Trial cal s r w a L K) (j t : ℕ) (x : Root τ L K n m d) :=
  P.regular x.2 ∧ ¬P.glitch j t x

theorem network_cubic (P : Trial cal s r w a L K) (z : Scene τ L K n m d) :
    Cubic (P.network z) (P.site z) (P.drive z) :=
  live_cubic (circuit z) (embedded z) _ _

theorem clear_test (he : P.clearAt j t x) (z : ↥(activeFilm x.2.book))
    (hz : distAt x.2.book.floorSite x.1 z ≤ j) :
    z ∈ P.bulk x.2 ↔ z ∈ lasting (route x.2) (t^8000) := by
  have hm : z ∈ active x.2 ↔ z ∈ lasting (route x.2) (t^8000) := by
    by_contra hn
    exact he.2 ⟨_,Nat.le_succ_of_le hz,.inl ⟨z,rfl,hn⟩⟩
  rw [← hm]
  refine ⟨fun h => P.bulk_subset x.2 h,fun h => ?_⟩
  by_contra hn
  exact he.2 ⟨_,Nat.le_succ_of_le hz,.inr ⟨z,rfl,h,hn⟩⟩

def companions (P : Trial cal s r w a L K) (Q : Trial cal s r w a M K)
    (hl : width R ≤ L) (hm : width R ≤ M) (j t : ℕ)
    (x : Root τ L K n m d) (y : Root τ M K n m d) :=
  P.clearAt j t x ∧ Q.clearAt j t y ∧ record hl x = record hm y ∧ j+t^8000+5 ≤ R

def alongside (P : Trial cal s r w a L K) (Q : Trial cal s r w a M K)
    (hl : width R ≤ L) (hm : width R ≤ M) (j t : ℕ)
    (x : Root τ L K n m d) (y : Root τ M K n m d) :=
  SubPair (link hl hm x y (j+t^8000)) (P.bulk x.2) (Q.bulk y.2)

theorem companions.alike (h : P.companions Q hl hm j t x y) :
    Alike (distAt x.2.book.floorSite x.1) j (link hl hm x y (j+t^8000))
      (P.bulk x.2) (Q.bulk y.2) := by
  have ht := at_lens h.2.2.1 h.2.2.2
  intro z w e hz
  rw [clear_test h.1 z hz,clear_test h.2.1 w ((ht.height e).symm.trans_le hz)]
  exact ht.lasting (m:=j) (k:=t^8000) le_rfl e hz

end Mott.Scene.Trial
