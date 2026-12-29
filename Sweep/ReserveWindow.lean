module

public import Sweep.ReserveSum

/-! # A grand second moment estimate for arbitrary finite windows and local marks -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Spatial
set_option synthInstance.maxSize 512

open Patch Catalogue Tags
variable {R L k n m d K : ℕ} {r t h w β ε : ℝ} {x y : Site L}
variable [NeZero K] [NeZero L]
  {f g : Finset (Film (Site L) K n m) → ℝ}
  (H : Dilute (cubicGraph L) K n m (cubicRates L r) t)
  (hl : width d ≤ L) (hd : d ≤ R) (hh : |h| ≤ 1/8)

abbrev FilmBag (L K n m : ℕ) [NeZero K] := Finset (Film (Site L) K n m)

variable {I : Type} {P : Weighted I} {U : Site L → FilmBag L K n m × I → ℝ}

def Reads (P : Weighted I) (d : ℕ) (U : Site L → FilmBag L K n m × I → ℝ) :=
  ∀ x i, i ∈ P.dom → (catalog (cubicGraph L) K n m).Local (sheet m (ball x d))
    (fun A => U x (A,i))

def Separate (P : Weighted I) (d : ℕ) (U : Site L → FilmBag L K n m × I → ℝ) :=
  ∀ x y, 2*d+1 < separation x y → ∀ A,
    P.eval (fun i => U x (A,i) * U y (A,i)) =
      P.eval (fun i => U x (A,i)) * P.eval (fun i => U y (A,i))

def pairBound (m d R c : ℕ) :=
  c * ((width (2*R+1):ℝ)^3 + c * (3 * pairSlack m d R))

omit [NeZero L] in
theorem Reads.bounds (hu : Reads P d U)
    {Z : Weighted (FilmBag L K n m)} (x : Site L) :
    ∀ z ∈ (Z.paired P).dom, U x z ∈ Set.Icc (0:ℝ) 1 := by
  rintro ⟨A,i⟩ ha
  exact (hu x i ((Z.mem_joint.mp ha).2)).1 A

include hd hh in
theorem grand_window (hp : P.total = 1) (hu : Reads P d U) (hs : Separate P d U)
    (hw : width (2*R+1) ≤ L) (A : Finset (Site L)) {b : Site L → ℝ} (hb : ∀ x, |b x| ≤ 1) :
    let W := (grand H h).paired P
    W.eval (fun z => blockSum W U A b z ^ 2) ≤ pairBound m d R #A := by
  intro W
  have hl' : width d ≤ L := by unfold width at *; omega
  exact block_sum (Weighted.paired_total _ (grand_total' H h) hp) hw
    (mul_nonneg (by norm_num) (pairSlack_pos m d R).le)
    (fun x => hu.bounds x)
    (fun x y he => grand_mixed H hl' hd hh hp (u := U x) (v := U y) (hu x) (hu y)
      he (hs x y (by omega))) A hb

omit [NeZero L] in
theorem Reads.protected_sum (hu : Reads P d U)
    {A D : Finset (Site L)} (ha : ∀ x ∈ A, ball x d ⊆ D)
    (W : Weighted (FilmBag L K n m × I)) (b : Site L → ℝ) (g : ℝ → ℝ) :
    (catalog (cubicGraph L) K n m).protectedOn univ (awayHoles K n (sheet m D))
      (fun Z => P.eval fun i => g (blockSum W U A b (Z,i))) := by
  intro p hp B hB
  refine P.eval_congr fun i hi => congrArg g ?_
  refine sum_congr rfl fun x hx => ?_
  have ht : sheet m (ball x d) ⊆ sheet m D :=
    product_subset_product (Subset.refl _) (ha x hx)
  have hr := (hu x i hi).protectedOn (D := univ) (R := awayHoles K n (sheet m D))
    (fun q hq => (away_support (cubicGraph L) (sheet m D) q hq).mono_left ht)
  rw [show U x (insert p B,i) = U x (B,i) from hr p hp B hB]

end Mott.Spatial
