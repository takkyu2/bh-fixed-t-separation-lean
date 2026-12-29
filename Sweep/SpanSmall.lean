module

public import Sweep.SpanGrid
public import Sweep.BlurResult

/-! # Pinned short components at a uniformly rooted site -/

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

set_option exponentiation.threshold 2500000
variable {B : Book τ L K n m (L^3) d} {π : Reel (L^3) n m}
open Spray Wind.Scale


variable {j k : ℕ} {u : Site L}

open Patch
variable {C p h : ℕ}


private theorem short_aux {X ι : Type} [Fintype X] [DecidableEq ι]
    (E : Switches ι X) (c : Toss ι) (S : Finset X) {z : X} {b : ℕ}
    (he : z ∈ Resolvent.mesh (E.run c) S ∧ z ∉ corePart E b (Resolvent.mesh (E.run c) S)) :
    #(loop (E.run c) z) ≤ b :=
  short_excluded E (P:=S) (c:=c) rfl (mem_sdiff.mpr he)

def bulk (x : Scene τ L K n m d) := corePart (circuit x) P.A.m (active x)

theorem bulk_subset (x : Scene τ L K n m d) : P.bulk x ⊆ active x := core_subset _ _ _

theorem bulk_short (x : Scene τ L K n m d) {z : ↥(activeFilm x.book)}
    (hz : z ∈ active x) (he : z ∉ P.bulk x) : #(loop (route x) z) ≤ P.A.m :=
  short_aux (circuit x) (coins x) (marks x.pin) ⟨hz,he⟩

def debris (x : Root τ L K n m d) :=
  ∃ z, x.2.book.floorSite z = x.1 ∧ z ∈ active x.2 ∧ z ∉ P.bulk x.2

def residue (u : Site L) : Test τ L K n m d := fun B π y =>
  flag (∃ z, B.floorSite z = u ∧ z ∈ kept (smallCircuit B π) y ∧
    z ∉ corePart (smallCircuit B π) P.A.m (kept (smallCircuit B π) y))

theorem residue_le (h : B.preparedFor P.A.Q P.A.m P.A.r) (u : Site L) :
    (P.draw B).eval (P.residue u B π) ≤ (P.A.Q:ℝ)*(P.A.m*P.A.r) := by
  let E := smallCircuit B π
  let T := univ.filter fun x => B.floorSite x = u
  let f := fun x (y : Toss B.Mark × Toss (activeFilm B)) =>
    x ∈ kept E y ∧ x ∉ lasting (E.run y.1) P.A.m
  refine ((P.draw B).event_union T f ?_ (g := fun y => ∃ x, B.floorSite x = u ∧
    x ∈ kept E y ∧ x ∉ corePart E P.A.m (kept E y))).trans ?_
  · rintro y _ ⟨z,hz,he⟩
    refine ⟨z,mem_filter.mpr ⟨mem_univ _,hz⟩,he.1,fun hw => ?_⟩
    exact (mem_lasting.mp hw).not_ge
      (short_aux E y.1 (marks y.2) he)
  have hr := P.hi.fits.small
  have hc : #T ≤ P.A.Q := (count_site _ _).symm.trans_le (h.1 u)
  refine (sum_le_sum (s:=T) (g:=fun _ => (P.A.m:ℝ)*P.A.r) ?_).trans ?_
  · intro z _
    rw [Weighted.event_flag,draw,Resolvent.blend,Weighted.paired_eval]
    refine (fair B.Mark).law.eval_upper (Coins.total _) fun c _ => ?_
    exact short_marked (uniformPins (↥(activeFilm B)) hr P.hi.fits.upper) (fun _ => rfl)
      (E.run c) z P.A.m
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (by positivity)

theorem debris_le (hp : P.paid n) : (P.root n).event P.debris ≤
    (P.A.Q:ℝ)*(P.A.m*P.A.r)+1/(L:ℝ)^12 := by
  rw [Weighted.event_flag,root,rooted,Weighted.paired_eval]
  refine (unif (Site L)).eval_upper (unif_total _) fun u _ => ?_
  have hr := P.hi.fits.small
  exact P.probability hp (P.residue u) (by positivity) (fun _ _ _ h => P.residue_le h u)
    fun _ _ _ => by unfold residue flag; split <;> norm_num

end Mott.Scene.Trial
