module

public import Sweep.TagTrace
public import Sweep.BagScale

/-! # The background occupation field reconstructed locally from the gas -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott.Tags
set_option synthInstance.maxSize 512

open Sweep.Loops
variable {S : Type} [Fintype S] [DecidableEq S] {k p n m N K : ℕ}
    {B : Matrix S S ℝ} {t h w : ℝ}

variable [NeZero K] {G : Vicinity S}

abbrev Back (S : Type) (n m : ℕ) := Fin (m+1) → Fin (n+1) → S → ℕ

def loads (A : Finset (Film S K n m)) : Back S n m :=
  fun j i x => ∏ p ∈ A with (j,x) ∈ support p, input (p j i) x

theorem loads_congr {A C : Finset (Film S K n m)} {j : Fin (m+1)} {x : S}
    (h : ∀ p, (j,x) ∈ support p → (p ∈ A ↔ p ∈ C)) (i : Fin (n+1)) :
    loads A j i x = loads C j i x := by
  have he : A.filter (fun p => (j,x) ∈ support p) = C.filter (fun p => (j,x) ∈ support p) := by
    ext p
    by_cases hx : (j,x) ∈ support p
    · simp only [mem_filter,h p hx]
    simp only [mem_filter,hx,and_false]
  rw [loads,loads,he]

theorem loads_pieces {z : Film S K n m} (rz : Routed G z) :
    loads (pieces G z) = (fun j i => input (z j i)) := by
  funext j i x
  unfold loads
  by_cases hx : (j,x) ∈ support z
  · rw [← cover_pieces rz] at hx
    obtain ⟨p,hp,ha⟩ := mem_biUnion.mp hx
    obtain ⟨hs,hc,he,hr⟩ := (mem_pieces rz).mp hp
    rw [prod_eq_single_of_mem p (mem_filter.mpr ⟨hp,ha⟩)]
    · rw [← hr,restrictTo,splice_input,ite_eq_left ha]
    intro q hq hne
    obtain ⟨hu,hb⟩ := mem_filter.mp hq
    obtain ⟨hs',hc',he',hr'⟩ := (mem_pieces rz).mp hu
    apply False.elim
    apply hne
    rw [← hr',← hr,← (G.cylinder m).comp_unique hs hc he ha,
      ← (G.cylinder m).comp_unique hs' hc' he' hb]
  have ha : (pieces G z).filter (fun p => (j,x) ∈ support p) = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun p hp => ?_
    obtain ⟨hu,hb⟩ := mem_filter.mp hp
    exact hx (((mem_pieces rz).mp hu).1 hb)
  rw [ha,prod_empty,input,vacant_row hx]
  rfl

end Mott.Tags

