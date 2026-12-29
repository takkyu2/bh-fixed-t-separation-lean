module

public import Sweep.LaneStart
public import Sweep.ReadBox

/-! # One physical root at all of the strip entrances -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott
set_option synthInstance.maxSize 512


open Wind
variable {τ : Type} {p k N M l₀ n m d L K : ℕ}

namespace Book
variable [NeZero K] [NeZero p] (B : Book (Fin (k+1) × τ) L K n m p d)
  {π : Reel p n m} (hπ : B.chart.Follows π) (c : Toss B.Mark)
  [DecidableEq τ] (h : Weeks k l₀ m) (α : Stamp N M ≃ τ)
  {D : Calendar τ l₀ d}

theorem through (hcal : B.cal = h.book D)
    (ho : StrictMono (fun i => D.layer (α (finProdFinEquiv.symm i))))
    (a : Fin p) (b : Fin (k+1)) (x : Site L)
    (hs : claimed (offsetPerm (B.contacts.replace c π) (h.cut b) a)
      (Recut.entry (h.time b 0) B (B.contacts.replace c π)) x) :
    (Lane.vehicle (B.panel hπ) α c (turn π)).SameCycle (Lane.initial k N M a)
      ((0,0),Lane.join b (B.localName h π b x)) := by
  let σ := B.contacts.replace c π
  obtain ⟨u,hu,hc⟩ := hs.2
  rw [mem_singleton.mp hu] at hc
  have hm := Recut.section_moved (h.time b 0) σ a (B.seat (h.cut b) x) hc
  let y := (offsetPerm σ (h.cut b)).symm (B.seat (h.cut b) x)
  have hy : markPort σ (h.cut b) y = sectionAt (h.time b 0,0) (B.seat (h.cut b) x) := by
    rw [markPort,show offsetPerm σ (h.cut b) y = _ from Equiv.apply_symm_apply _ _]
    rfl
  have ha := (dial_section σ a y).mp (hm.trans ((hy ▸ mark_same σ (h.cut b) y :
    (dial σ).SameCycle _ (sectionAt (h.time b 0,0) (B.seat (h.cut b) x)))).symm)
  let R := Lane.vehicle (B.panel hπ) α c (turn π)
  have hh : R.SameCycle (Lane.initial k N M a) (Lane.initial k N M y) := by
    refine follow (A := fun i => R.SameCycle (Lane.initial k N M a) (Lane.initial k N M i)) .rfl ha ?_
    intro i hi
    have he := B.cyclic_return α hπ c (by rw [hcal]; exact h.ordered D α ho) i
    change R.SameCycle _ (Lane.initial k N M (turn (B.contacts.replace c π) i))
    rw [← he]
    exact Perm.sameCycle_pow_right.mpr hi
  have ht := B.first_row hπ c h α hcal ho y b
  change R.SameCycle _ ((0,0),Lane.join b (past π (markPort σ (h.cut b) y))) at ht
  rw [hy] at ht
  exact hh.trans ht

end Book
end Mott

