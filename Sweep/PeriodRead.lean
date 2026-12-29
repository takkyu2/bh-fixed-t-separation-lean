module

public import Sweep.PeriodLens

/-! # Local observability of counts and of the interval between consecutive length tests -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Scene
set_option synthInstance.maxSize 512


open Wind Wind.Resolvent Wind.Full Spatial Sweep.Chain Sweep.FilmEnergy
variable {τ : Type} {L M K n m d a : ℕ} [NeZero K] [NeZero L] [NeZero M]
  [Fintype τ] [DecidableEq τ] {s r w : ℝ} {cal : Calendar τ m d}


open Patch
variable {R k j l : ℕ} {hl : width R ≤ L} {hm : width R ≤ M}
  {x : Root τ L K n m d} {y : Root τ M K n m d}

set_option exponentiation.threshold 200000


abbrev Question (τ : Type) (K n m d : ℕ) [NeZero K] [Fintype τ] :=
  ∀ (L : ℕ) [NeZero L], Root τ L K n m d → Prop

def Decided (R : ℕ) (E : Question τ K n m d) :=
  ∀ {L M : ℕ} [NeZero L] [NeZero M] (hl : width R ≤ L) (hm : width R ≤ M)
    (x : Root τ L K n m d) (y : Root τ M K n m d),
    record hl x = record hm y → E L x → E M y

omit [DecidableEq τ] in
theorem Decided.read {E : Question τ K n m d} (h : Decided R E) :
    ReadsAt R (fun L _ x => flag (E L x)) :=
  fun hl hm x y e => congrArg flag (propext ⟨h hl hm x y e,h hm hl y x e.symm⟩)

def census (x : Root τ L K n m d) := countAt x.2.book.floorSite x.1

theorem census_eq (h : record hl x = record hm y) (hR : 5 ≤ R) :
    census x = census y := by
  have ht := (at_lens h (show 0+5 ≤ R from hR)).toRelay
  rw [census,census,count_site,count_site]
  exact ht.pair.card ht.fibre ht.flip.fibre

theorem census_decided (hR : 5 ≤ R) (j : ℕ) :
    Decided R (K := K) (τ := τ) (n := n) (m := m) (d := d) (fun _ _ x => j < census x) :=
  fun _ _ _ _ e he => he.trans_eq (census_eq e hR)

def interval (j : ℕ) (x : Root τ L K n m d) :=
  ∃ z, x.2.book.floorSite z = x.1 ∧ z ∈ lasting (route x.2) (j^8000) ∧
    z ∉ lasting (route x.2) ((j+1)^8000)

theorem interval_decided (hr : (j+1)^8000+5 ≤ R) :
    Decided R (K := K) (τ := τ) (n := n) (m := m) (d := d) (fun _ _ x => interval j x) := by
  intro L M iL iM hl hm x y e
  have ht := (at_lens e hr).toRelay
  rintro ⟨z,hz,h₁,h₂⟩
  have ha : distAt x.2.book.floorSite x.1 z ≤ 0 := (distAt_zero.mpr hz).le
  obtain ⟨w,hw⟩ := ht.here z (ha.trans (Nat.zero_le _))
  have hlow : 0+j^8000 ≤ (j+1)^8000 := by rw [zero_add]; exact Nat.pow_le_pow_left (by omega) _
  exact ⟨w,(ht.center hw).mp hz,(ht.lasting hlow hw ha).mp h₁,
    fun h => h₂ ((ht.lasting (zero_add _).le hw ha).mpr h)⟩

end Mott.Scene
