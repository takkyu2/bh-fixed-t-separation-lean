module

public import Sweep.BeamStep

/-! # Bounds for nearest-slot pairs when received costs are small -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Spatial
set_option synthInstance.maxSize 512


open Sweep.Chain
variable {T a b c : ℝ}

variable {X : Type} [Fintype X] {K : Matrix X X ℝ} {U V : X → ℝ}
variable {L : ℕ} [NeZero L] {s : X → Site L} {q : Axis → X → ℝ} {u v : Site L}

open Wind Wind.Resolvent Patch
variable {h t j R : ℕ} {x y : X} {δ : ℝ} {r : Site L → ℕ}


theorem span_mono (ht : t ≤ h) : spanSize t ≤ spanSize h :=
  Nat.mul_le_mul (Nat.pow_le_pow_left (show width (t+1) ≤ width (h+1) by
    unfold width; omega) _) ht

omit [NeZero L] in
theorem localChain.soft (ha : localChain K s u t) (hk : Markov K) (hs : UnitRange K s)
    (ht : t ≤ h) (hd : 0 ≤ δ)
    (hc : ∀ v, separation u v ≤ h+2 → collectAt s (receivedCost K U) v ≤ δ^2)
    (hx : nearest s u x) (hy : separation u (s y) ≤ separation u (s x)+1) :
    |U x-U y| ≤ spanSize h * (2*δ) := by
  obtain ⟨j,_,⟨z,hz⟩,he⟩ := ha.2.2.2
  have hh := (hx z).trans hz
  have ha₁ := he x y (Nat.le_succ_of_le hh) (hy.trans (Nat.succ_le_succ hh))
  let D := vicinityAt s u (t+1)
  obtain ⟨S,hS,_,hu⟩ := path_covered (u:=U) (U:=D) (c:=fun _ => 2*δ)
    (fun _ => by positivity)
    (fun a b he => ⟨he.1,step_cost hk hs he hd (fun v hv => hc v (by omega))⟩)
    (show Relation.ReflTransGen (Next K 2 D) x y from ha₁)
  rw [sum_const,nsmul_eq_mul] at hu
  exact hu.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
    ((card_le_card hS).trans (ha.2.2.1.trans (span_mono ht)))) (by positivity))

omit [NeZero L] in
theorem exists_nearest (ha : routes K s r) (u : Site L) : ∃ x, nearest s u x := by
  obtain ⟨_,_,⟨x,_⟩,_⟩ := (ha u).2.2.2
  obtain ⟨a,_,h⟩ := exists_min_image univ (fun y => separation u (s y)) ⟨x,mem_univ _⟩
  exact ⟨a,fun y => h y (mem_univ _)⟩

end Mott.Spatial
