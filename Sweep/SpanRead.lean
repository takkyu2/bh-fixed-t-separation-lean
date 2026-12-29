module

public import Sweep.SpanDebris

/-! # Reading local graph connectivity by a finite cycle search -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Scene.Trial
set_option synthInstance.maxSize 512


open Wind Wind.Resolvent Wind.Full Spatial Sweep.Chain Sweep.FilmEnergy
variable {τ : Type} {L M K n m d a : ℕ} [NeZero K] [NeZero L] [NeZero M]
  [Fintype τ] [DecidableEq τ] {s r w : ℝ} {cal : Calendar τ m d}

variable (P : Trial cal s r w a L K)

set_option exponentiation.threshold 5000000

open Patch
variable {p j k R C : ℕ}

variable {u t D : ℕ}


def linked (u : ℕ) (x : Root τ L K n m d) :=
  spanned (circuit x.2) (P.bulk x.2) (distAt x.2.book.floorSite x.1) u

def searchFails (u t : ℕ) (x : Root τ L K n m d) :=
  ¬ spanned (circuit x.2) (lasting (route x.2) (t^8000)) (distAt x.2.book.floorSite x.1) u

def glitch (u t : ℕ) (x : Root τ L K n m d) :=
  ∃ y, separation x.1 y ≤ u+1 ∧ (mismatch t (y,x.2) ∨ P.debris (y,x.2))

theorem readable (hr : u+1+t^8000+5 ≤ R) :
    Decided R (τ:=τ) (K:=K) (n:=n) (m:=m) (d:=d) (fun _ _ => searchFails u t) := by
  intro L M iL iM hl hm x y e
  have h := (at_lens e hr).toRelay
  have hv := h.span_iff (Nat.le_add_right (u+1) (t^8000))
    (h.lasting (show u+1+t^8000 ≤ u+1+t^8000 from le_rfl))
  exact fun hx hy => hx (hv.mpr hy)

theorem accurate (x : Root τ L K n m d) (he : ¬P.glitch u t x) :
    P.linked u x ↔ ¬searchFails u t x := by
  rw [searchFails,not_not]
  refine (Relay.diag (coins x.2) (off_lens x 0 0).left (u+1)).span_iff le_rfl ?_
  rintro z _ rfl hz
  have hm : z ∈ active x.2 ↔ z ∈ lasting (route x.2) (t^8000) := by
    by_contra hn
    exact he ⟨_,hz,.inl ⟨z,rfl,hn⟩⟩
  rw [← hm]
  refine ⟨fun h => P.bulk_subset x.2 h,fun h => ?_⟩
  by_contra hn
  exact he ⟨_,hz,.inr ⟨z,rfl,h,hn⟩⟩

theorem linked_of_regular (hu : P.A.Q ≤ u) (hw : width (u+1) ≤ L)
    (x : Root τ L K n m d) (hx : P.regular x.2) : P.linked u x :=
  hx.2.1.spanned (x.2.book.floor_built _) (c:=coins x.2) (P:=Spray.marks x.2.pin) rfl
    hx.1.1 hu hw x.1

end Mott.Scene.Trial
