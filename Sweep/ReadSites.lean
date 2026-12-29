module

public import Sweep.ReadPairs

/-! # Recovering the paired ports and physical steps from a common record -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Book
set_option synthInstance.maxSize 512

variable {τ : Type} {L K n m p d : ℕ} [NeZero K]
  {B : Book τ L K n m p d} {π ρ : Reel p n m}
  {s v : Port p n m} {x y : Site L} {t : Stamp n m}

open Wind Wind.Resolvent

variable {M p' : ℕ} {C : Book τ M K n m p' d}
  {w : Port p' n m} {ξ : Noise L K n m} {η : Noise M K n m}

open Spatial
variable {u : Site L} {v' : Site M}
  {S : Site L → Site M → Prop} {l r : ℕ}

open Patch Tags
variable [NeZero L] [NeZero M] {R : ℕ}
  {hl : width R ≤ L} {hm : width R ≤ M}
  {x' y' : Site M}


def recordAt (B : Book τ L K n m p d) (hl : width R ≤ L) (u : Site L)
    (ξ : Noise L K n m) :=
  survey (pointAt hl u) B.two B.cal B.bag ξ

omit [NeZero L] [NeZero M] in
theorem record_seat (h : B.recordAt hl u ξ = C.recordAt hm v' η)
    (e : street hl hm u v' x x') (f : street hl hm u v' y y') (t : Stamp n m) (k : ℕ) :
    Seated B.bag t x k y ↔ Seated C.bag t x' k y' := by
  obtain ⟨a,rfl,rfl⟩ := e
  obtain ⟨b,rfl,rfl⟩ := f
  exact iff_of_eq (congrArg (fun q => q.seats t a k b) h)

omit [NeZero M] in
theorem record_offer (h : B.recordAt hl u ξ = C.recordAt hm v' η)
    (hs : separation u (B.chart.site s) < R) :
    ∃ w : Port p' n m, B.Coupled C (street hl hm u v') s w ∧
      street hl hm u v' (B.chart.dest s) (C.chart.dest w) := by
  obtain ⟨a,ha⟩ := street_at hl hm v' hs.le
  obtain ⟨b,hb⟩ := street_at hl hm v' ((cubic_sep u (B.follows_edge s)).2.trans hs)
  obtain ⟨w,ht,hw,hk,hd⟩ := C.seated_iff.mp ((record_seat h ha hb _ _).mp (B.seated s))
  exact ⟨w,⟨ht.symm,hw.symm ▸ ha,hk.symm⟩,hd.symm ▸ hb⟩

theorem record_move (h : B.recordAt hl u ξ = C.recordAt hm v' η)
    (e : B.Coupled C (street hl hm u v') s w)
    (hs : separation u (B.chart.site s) < R) :
    street hl hm u v' (B.chart.dest s) (C.chart.dest w) ∧ B.slotKey s = C.slotKey w := by
  obtain ⟨b,hb,hd⟩ := record_offer h hs
  have hw : b = w := (B.port_pair C street_pair hb e).mp rfl
  subst b
  refine ⟨hd,Prod.ext (funext fun i => ?_) e.2.2⟩
  exact (disp_jump B i s).trans ((street_jump e.2.1 hd (B.follows_edge s) i).trans
    (disp_jump C i w).symm)

end Mott.Book
