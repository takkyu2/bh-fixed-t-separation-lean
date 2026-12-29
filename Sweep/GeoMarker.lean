module

public import Sweep.GeoExplore
public import Sweep.Neutral

/-! # Exponential markers on the actual cluster, with arbitrary additive marks -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Sweep.Geo
set_option synthInstance.maxSize 512

open Sweep.Bits Sweep.Cluster
variable {S : Type} [Fintype S] [DecidableEq S] {A : S → Finset S}
  {x y : S} {n : ℕ} {C D : Finset (Finset S)}

variable {Ω : Type} [DecidableEq Ω] {X : Ω → Finset S}
  {w : Ω → ℝ} {P R T U B : Finset S} {J K H : Finset Ω}

def patch (A : S → Finset S) (X : Ω → Finset S) (x : S)
    (K : Finset Ω) (C : Finset (Finset S)) := flood A X univ {x} K C

def found (A : S → Finset S) (X : Ω → Finset S) (x : S)
    (K : Finset Ω) (C : Finset (Finset S)) := touched X (patch A X x K C) K

def marker (A : S → Finset S) (X : Ω → Finset S) (d : Ω → ℝ) (x : S)
    (n : ℕ) (K : Finset Ω) (C : Finset (Finset S)) :=
  Real.exp (toll n * (patch A X x K C).card + ∑ z ∈ found A X x K C, d z)

omit [DecidableEq Ω] in
theorem patch_mem : x ∈ patch A X x K C :=
  seeded _ _ _ _ _ _ (mem_inter.mpr ⟨mem_singleton_self _,mem_univ _⟩)

omit [DecidableEq Ω] in
theorem patch_step (h : x ∈ patch A X y K C) {z : S} (he : Joined A C x z) :
    z ∈ patch A X y K C := stable_flood x h (mem_univ _) z (mem_univ _) he

omit [DecidableEq Ω] in
theorem patch_close : Closed X K (patch A X x K C) := closed_flood

omit [DecidableEq Ω] in
theorem patch_found (A : S → Finset S) (X : Ω → Finset S) (x : S)
    (K : Finset Ω) (C : Finset (Finset S)) :
    patch A X x (found A X x K C) C = patch A X x K C := by
  let J := found A X x K C
  have h : patch A X x J C ⊆ patch A X x K C := by
    exact flooded (seeded _ _ _ _ _ _) stable_flood
      (fun z hz => patch_close z (mem_filter.mp hz).1)
  apply Subset.antisymm h
  refine flooded (seeded _ _ _ _ _ _) stable_flood ?_
  intro z hz y hy he
  exact patch_close z (mem_filter.mpr ⟨hz,y,h hy,he⟩) y hy he

def boost (w d : Ω → ℝ) (z : Ω) := w z * Real.exp (d z)

omit [Fintype S] [DecidableEq S] [DecidableEq Ω] in
theorem boost_pos (hw : ∀ z, 0 ≤ w z) (d : Ω → ℝ) (z : Ω) :
    0 ≤ boost w d z := mul_nonneg (hw z) (Real.exp_pos _).le

omit [DecidableEq Ω] in
theorem price_found (d : Ω → ℝ) (A : S → Finset S) (X : Ω → Finset S) (x : S)
    (n : ℕ) (K : Finset Ω) (C : Finset (Finset S)) :
    prize A X (fun z => Real.exp (d z)) n univ {x} (found A X x K C) C =
      marker A X d x n K C := by
  have h : ∀ z ∈ found A X x K C, Hits X (patch A X x (found A X x K C) C) z := by
    rw [patch_found]
    exact fun _ hz => (mem_filter.mp hz).2
  unfold patch at h
  unfold prize
  dsimp only
  rw [ite_eq_left h,← Real.exp_sum,marker,Real.exp_add]
  exact congrArg (fun U : Finset S => Real.exp (toll n*U.card) *
    Real.exp (∑ z ∈ found A X x K C, d z)) (patch_found A X x K C)

omit [DecidableEq Ω] in
theorem marker_upper (h : K ⊆ H) (A : S → Finset S) (X : Ω → Finset S) (d : Ω → ℝ)
    (x : S) (n : ℕ) (C : Finset (Finset S)) :
    marker A X d x n K C ≤ ∑ J ∈ H.powerset,
      Mott.flag (J ⊆ K) * prize A X (fun z => Real.exp (d z)) n univ {x} J C := by
  have hs : found A X x K C ⊆ K := filter_subset _ _
  have hh := single_le_sum (f := fun J => Mott.flag (J ⊆ K) *
    prize A X (fun z => Real.exp (d z)) n univ {x} J C)
    (fun _ _ => mul_nonneg (Mott.flag_nonneg _)
      (prize_nonneg (fun _ => (Real.exp_pos _).le) _ _ _ _ _ _ _)) (mem_powerset.mpr (hs.trans h))
  rwa [Mott.flag_one hs,one_mul,price_found] at hh

omit [DecidableEq Ω] in
theorem prize_scale (A : S → Finset S) (X : Ω → Finset S) (w d : Ω → ℝ)
    (x : S) (n : ℕ) (J : Finset Ω) (C : Finset (Finset S)) :
    prize A X (boost w d) n univ {x} J C =
      (∏ z ∈ J, w z) * prize A X (fun z => Real.exp (d z)) n univ {x} J C := by
  simp only [prize,boost,prod_mul_distrib]
  split <;> ring

end Sweep.Geo
