module

public import Sweep.BeamPair

/-! # Propagation of near-constancy along a spatial geodesic -/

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


omit [NeZero L] in
theorem routes.touch (ha : routes K s r) (hk : Markov K) (hs : UnitRange K s)
    (ht : r u ≤ h) (hv : r v ≤ h) (hd : 0 ≤ δ)
    (hc : ∀ w, separation u w ≤ h+2 → collectAt s (receivedCost K U) w ≤ δ^2)
    (hf : ∀ w, separation v w ≤ h+2 → collectAt s (receivedCost K U) w ≤ δ^2)
    (he : separation u v ≤ 1) (hx : nearest s u x) (hy : nearest s v y) :
    |U x-U y| ≤ spanSize h * (2*δ) := by
  rcases le_total (separation v (s y)) (separation u (s x)) with h'|h'
  · exact (ha u).soft hk hs ht hd hc hx ((sep_triangle _ v _).trans
      ((Nat.add_le_add he h').trans_eq (Nat.add_comm _ _)))
  rw [abs_sub_comm]
  exact (ha v).soft hk hs hv hd hf hy ((sep_triangle _ u _).trans
    ((Nat.add_le_add ((sep_symm _ _).trans_le he) h').trans_eq (Nat.add_comm _ _)))

theorem routes.diameter (ha : routes K s r) (hk : Markov K) (hs : UnitRange K s)
    (ht : ∀ w, separation u w ≤ R → r w ≤ h) (hd : 0 ≤ δ)
    (hc : ∀ w, separation u w ≤ R+h+2 → collectAt s (receivedCost K U) w ≤ δ^2)
    (hx : nearest s u x) (hy : nearest s v y) (hv : separation v u ≤ j) (hj : j ≤ R) :
    |U y-U x| ≤ (j+1:ℝ)*(spanSize h * (2*δ)) := by
  have he (w) (hw : separation w u ≤ R) (w') (hw' : separation w w' ≤ h+2) :=
    hc w' ((sep_triangle _ w _).trans (by rw [sep_symm u w]; omega))
  induction j generalizing v y with
  | zero =>
    have h₀ := sep_zero_iff.mp (Nat.eq_zero_of_le_zero hv)
    subst v
    rw [Nat.cast_zero,zero_add,one_mul]
    exact (ha u).soft hk hs (ht u (by simp)) hd (he u (by simp)) hy
      (Nat.le_succ_of_le (hx _))
  | succ j ih =>
    rw [Nat.cast_succ,add_mul,one_mul]
    by_cases hv' : v = u
    · exact (ih hy (by simp [hv']) (by omega)).trans (le_add_of_nonneg_right (by positivity))
    obtain ⟨e,hv',hh,_⟩ := step_toward hv'
    have he₁ : separation v (dst e) ≤ 1 := hv' ▸ Scene.short_edge e
    obtain ⟨z,hz⟩ := exists_nearest ha (dst e)
    rw [add_comm]
    refine (abs_sub_le _ (U z) _).trans (add_le_add ?_ (ih hz (by omega) (by omega)))
    exact ha.touch hk hs (ht _ ((sep_symm _ _).trans_le (by omega)))
      (ht _ ((sep_symm _ _).trans_le (by omega))) hd (he _ (by omega)) (he _ (by omega)) he₁ hy hz

end Mott.Spatial
