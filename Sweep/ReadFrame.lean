module

public import Sweep.ReadGate

/-! # Spatial records in centred coordinates with all times retained -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Spatial
set_option synthInstance.maxSize 512

open Patch Tags
variable {τ : Type} {L M P K n m p d κ R : ℕ} [NeZero K] {cal : Calendar τ m d}
  {A A' : FilmBag L K n m} {t : Stamp n m} {x y : Site L} {k : ℕ}

open Book
variable {ξ ξ' : Noise L K n m} {hk : 2 ≤ K} {hl : width R ≤ L} {u : Site L}


abbrev Disk (R : ℕ) := ↥(ball (Patch.origin R) R)

@[ext] structure Survey (R K n m : ℕ) where
  seats : Stamp n m → Disk R → ℕ → Disk R → Prop
  gates : Stamp n m → Disk R → Disk R → Prop
  rolls : Disk R → Dice K n m

def survey (e : Disk R → Site L) (hk : 2 ≤ K) (cal : Calendar τ m d)
    (A : FilmBag L K n m) (ξ : Noise L K n m) : Survey R K n m where
  seats t a k b := Seated A t (e a) k (e b)
  gates t a b := GateAt hk cal A t (e a) (e b)
  rolls a := ξ (e a)

variable [NeZero L]

def pointAt (hl : width R ≤ L) (u : Site L) (a : Disk R) :=
  locate (centred hl u) a

theorem point_distance (hl : width R ≤ L) (u : Site L) (a : Disk R) :
    separation u (pointAt hl u a) = separation (Patch.origin R) a :=
  centre_iso hl u a

theorem point_bound (hl : width R ≤ L) (u : Site L) (a : Disk R) :
    separation u (pointAt hl u a) ≤ R := (point_distance hl u a).trans_le (mem_ball.mp a.property)

theorem point_onto (hl : width R ≤ L) (h : separation u x ≤ R) :
    ∃ a, pointAt hl u a = x := by
  have hh := centred_cover hl h
  rw [← locate_window] at hh
  obtain ⟨z,_,rfl⟩ := mem_map.mp hh
  rw [centre_iso] at h
  exact ⟨⟨z,mem_ball.mpr h⟩,rfl⟩

omit [NeZero L] in
theorem point_inj (hl : width R ≤ L) (u : Site L) :
    Function.Injective (pointAt hl u) :=
  fun _ _ e => Subtype.ext ((locate (centred hl u)).injective e)

set_option maxHeartbeats 450000 in
theorem survey_local (hk : 2 ≤ K) (cal : Calendar τ m d) (hl : width R ≤ L)
    (hA : ∀ z, (∃ c ∈ sheet m (ball u R), c ∈ support z) → (z ∈ A ↔ z ∈ A'))
    (hξ : ∀ x ∈ ball u R, ξ x = ξ' x) :
    survey (pointAt hl u) hk cal A ξ = survey (pointAt hl u) hk cal A' ξ' := by
  have he (a : Disk R) (t : Stamp n m) (z : Film (Site L) K n m) (hz : (t.1,pointAt hl u a) ∈ support z) :=
    hA z ⟨(t.1,pointAt hl u a),mem_product.mpr ⟨mem_univ t.1,Tags.mem_ball.mpr (point_bound hl u a)⟩,hz⟩
  refine Survey.ext ?_ ?_ ?_
  · exact funext fun t => funext fun a => funext fun k => funext fun b =>
      propext (seated_congr (y := pointAt hl u b) (k := k) (he a t))
  · exact funext fun t => funext fun a => funext fun b => propext (gate_congr (cal := cal) (y := pointAt hl u b) hk (he a t))
  exact funext fun a => hξ _ (mem_ball.mpr (point_bound hl u a))

end Mott.Spatial
