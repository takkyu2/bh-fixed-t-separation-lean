module

public import Sweep.PeriodDirect

/-! # Transporting realized switch states through a window -/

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


def link (hl : width R ≤ L) (hm : width R ≤ M) (x : Root τ L K n m d)
    (y : Root τ M K n m d) (k : ℕ) :=
  x.2.book.RoadLink y.2.book (street hl hm x.1 y.1) x.1 k

theorem off_lens (x : Root τ L K n m d) (o : Site L) (k : ℕ) :
    Lens (circuit x.2) (smallCircuit x.2.book (realize x.2)) (coins x.2) (fun _ => false)
      x.2.book.floorSite x.2.book.floorSite x.2.book.floorStep x.2.book.floorStep
      x.1 o x.1 o k Eq :=
  x.2.book.same_floor (aligned _).follows (x.2.book.roll_follows _)
    (coins x.2) (x.2.book.undo_straight _) _ _ _

theorem match_lens (h : record hl x = record hm y) (hr : k+5 ≤ R)
    {o : Site L} {p : Site M} (ho : street hl hm x.1 y.1 (x.1+o) (y.1+p)) :
    Lens (circuit x.2) (circuit y.2) (coins x.2) (coins y.2)
      x.2.book.floorSite y.2.book.floorSite x.2.book.floorStep y.2.book.floorStep
      x.1 o y.1 p k (link hl hm x y k) := by
  have hx := off_lens x o k
  have hy := off_lens y p k
  have ht := (Book.record_road h (show k+4 < R by omega)).lens le_rfl ho
  refine ⟨⟨⟨ht.pair,ht.here,ht.there,ht.height,?_,?_,hx.left,hy.left⟩,
    hx.built,hy.built,hx.tight,hy.tight⟩,ht.same,ht.value⟩
  · intro a b c d e f
    exact (hx.step rfl rfl).trans ((ht.step e f).trans (hy.step rfl rfl).symm)
  intro a b c d e f
  exact (hx.may rfl rfl).trans ((ht.may e f).trans (hy.may rfl rfl).symm)

theorem at_lens (h : record hl x = record hm y) (hr : k+5 ≤ R) :
    Lens (circuit x.2) (circuit y.2) (coins x.2) (coins y.2)
      x.2.book.floorSite y.2.book.floorSite x.2.book.floorStep y.2.book.floorStep
      x.1 0 y.1 0 k (link hl hm x y k) := by
  refine match_lens h hr ?_
  rw [add_zero,add_zero]
  obtain ⟨v,hv⟩ := street_at hl hm y.1 (show separation x.1 x.1 ≤ R by simp)
  have he := street_dist hv
  rw [sep_self,eq_comm,sep_zero_iff] at he
  rwa [he.symm] at hv

end Mott.Scene
