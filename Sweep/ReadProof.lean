module

public import Sweep.ReadContact

/-! # One record value for each exchange coefficient in every sufficiently large box -/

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

variable [NeZero p] [NeZero p']


theorem record_sends (h : B.recordAt hl u ξ = C.recordAt hm v' η) (hr : l < R) :
    B.Sends C u l (street hl hm u v') ξ η := by
  refine ⟨fun s hs => ?_,fun _ _ e hs => record_move h e (hs.trans_lt hr),
    fun i hi => record_mark h i (hi.imp (·.trans_lt hr) (·.trans_lt hr)),?_⟩
  · obtain ⟨w,e,_⟩ := record_offer h (hs.trans_lt hr)
    exact ⟨w,e⟩
  rintro _ _ ⟨a,rfl,rfl⟩ _
  exact congrArg (fun q => q.rolls a) h

theorem record_road (h : B.recordAt hl u ξ = C.recordAt hm v' η) (hr : l < R) :
    B.Road C u v' l (street hl hm u v') ξ η :=
  ⟨street_pair,fun _ _ e => street_dist e,record_sends h hr,by
    rw [street_flip]; exact record_sends h.symm hr⟩

theorem point_add (hl : width R ≤ L) (u : Site L) (a : Disk R) :
    u + pointAt hl 0 a = pointAt hl u a := by
  funext i
  simp [pointAt,locate,centred,Frame.loc,sub_eq_add_neg,add_assoc]

variable [Fintype τ] [DecidableEq τ]

theorem record_field (h : B.recordAt hl u ξ = C.recordAt hm v' η)
    {m₀ k j : ℕ} (hr : k+m₀+1+j+5 ≤ R) (a : Disk R)
    (r : ℝ) (b : LocalTerm) (i : Axis) :
    B.rollField m₀ k j r b i (pointAt hl 0 a) ξ u =
      C.rollField m₀ k j r b i (pointAt hm 0 a) η v' := by
  apply (record_road h (show k+m₀+1+j+4 < R by omega)).field le_rfl
  exact ⟨a,(point_add _ _ _).symm,(point_add _ _ _).symm⟩

end Mott.Book
