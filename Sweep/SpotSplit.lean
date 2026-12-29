module

public import Sweep.SpotUnion

/-! # The three ways to fail the local reading test -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Spatial
set_option synthInstance.maxSize 512


open Sweep.Chain Scene Scene.Trial Weighted
open scoped Fin.NatCast
variable {L b k j l R : ℕ} [NeZero L] [NeZero b]
  {T c d e z : ℝ} {u v : Site L} {Ω : Type} {P : Weighted Ω}

variable {A : Ω → Canvas L} {I : Axis → ℕ → Ω → Site L → ℝ}

variable {h : ℕ} {δ ε : ℝ} {r : Site L → ℕ}

open Patch Wind.Resolvent
variable {M : ℕ} [NeZero M] {H : Ω → Site L → ℕ} {f : Ω → Site L → ℝ}


namespace Canvas
variable (D : Canvas L)
def difficulty (r : Site L → ℕ) (u : Site L) : ℝ := ↑(r (D.o+u) + #(D.groupAt u))
def sizeAt (u : Site L) := D.spread u + |D.F u|

omit [NeZero L] in
theorem sizeAt_nn (u : Site L) : 0 ≤ D.sizeAt u :=
  add_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (abs_nonneg _)

omit [NeZero b] [NeZero L] in
theorem clean_or (ha : ¬D.clean r u b h δ T) :
    (∃ v, separation u v ≤ 9*b ∧ ↑h < D.difficulty r v) ∨
    (∃ v, separation u v ≤ reach b h ∧ T < D.sizeAt v) ∨
    (∃ v, separation u v ≤ reach b h ∧ δ^2 < D.localCost T v) := by
  by_contra hn
  rw [not_or,not_or] at hn
  apply ha
  constructor
  · intro v hv
    by_contra! ht
    exact hn.1 ⟨v,hv,Nat.cast_lt.mpr ht⟩
  intro v hv
  exact ⟨le_of_not_gt fun ht => hn.2.1 ⟨v,hv,ht⟩,le_of_not_gt fun ht => hn.2.2 ⟨v,hv,ht⟩⟩

end Canvas

omit [NeZero L] in
theorem fail_split (P : Weighted Ω) (A : Ω → Canvas L) (H : Ω → Site L → ℕ)
    (u : Site L) (b h : ℕ) (δ T : ℝ) :
    P.event (fun x => ¬(A x).clean (H x) u b h δ T) ≤
      P.event (exceed (fun x => (A x).difficulty (H x)) (9*b) h u) +
      (P.event (exceed (fun x => (A x).sizeAt) (reach b h) T u) +
      P.event (exceed (fun x => (A x).localCost T) (reach b h) (δ^2) u)) := by
  refine le_trans ?_ (add_le_add le_rfl (P.event_or _ _))
  refine le_trans ?_ (P.event_or _ _)
  exact P.event_mono fun x _ ha => (A x).clean_or ha

end Mott.Spatial
