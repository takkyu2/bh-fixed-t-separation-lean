module

public import Sweep.TouchSymmetry

/-! # Factoring the contact count of disjoint unions of complete fine arcs -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Wind.Resolvent
set_option synthInstance.maxSize 512

variable {α : Type} [Fintype α] {f g : Perm α} {x y z a b : α}
  {B P C : Finset α} {q d : α → ℝ}

variable {ι : Type} [Fintype ι] [DecidableEq ι] (D : Switches ι α)
  {i : ι} {c : Toss ι}


variable {d : Toss ι} {U : Finset α}

open Sweep.Chain
variable {L Q m : ℕ} [NeZero L] {s : α → Site L} {u : α → ℝ}

open Sweep.Current Sweep.Bose
variable {q₃ : Axis → α → ℝ} {R δ : ℝ} {j : Axis}

variable {ρ : ℝ} {F : ℕ}

variable {κ : ℝ}

open Spray
variable (S : Spray α) {J N t k n : ℕ} {r η : ℝ}

open TestSet




def touchMass (P : Finset α) (c : Toss ι) := touchSum D P c P P

def touchDensity (P : Finset α) (c : Toss ι) :=
  touchMass D P c / (#(mesh (D.run c) P):ℝ)^2

omit [Fintype ι] in
theorem span_bridges (f : Perm α) (P A B : Finset α) :
    bridges D A (spanUnion f P B) = ∑ y ∈ B, bridges D A (shard f P y) := by
  simp only [bridges,flow,spanUnion,sum_biUnion (span_separate f P B)]

omit [Fintype ι] in
theorem touch_union (hb : D.Built) (hd : Disjoint U B) (P : Finset α) (c : Toss ι) :
    bridges D (spanUnion (D.run c) P U) (spanUnion (D.run c) P B) =
      touchSum D P c U B := by
  rw [bridges_swap D hb,span_bridges,touchSum]
  refine sum_congr rfl fun x hx => ?_
  rw [bridges_swap D hb,span_bridges]
  refine sum_congr rfl fun y hy => ?_
  have h : y ≠ x := fun he => disjoint_left.mp hd hx (he ▸ hy)
  rw [touchTable,ite_eq_right h]

omit [Fintype ι] in
theorem touch_factor_aux (hb : D.Built) (hA : U ⊆ P) (hB : B ⊆ P)
    (hv : 0 < (#(mesh (D.run c) P):ℝ)) {e : ℝ} (a : α → ℝ)
    (h : ∀ I ⊆ P, ∀ J ⊆ P, |touchSum D P c I J -
      (∑ x ∈ I, a x) * (∑ y ∈ J, spanSize (D.run c) P y)| ≤ e) :
    |touchSum D P c U B - touchDensity D P c * #(spanUnion (D.run c) P U) *
      #(spanUnion (D.run c) P B)| ≤ 4*e := by
  simp only [span_count] at h
  have h₁ := h _ hA P Subset.rfl
  have h₂ := h P Subset.rfl P Subset.rfl
  rw [span_all] at h₁ h₂
  have h' := h P Subset.rfl U hA
  rw [touchSum_swap D hb] at h'
  exact share_symmetric (h _ hA _ hB) h₁ h' h₂
    hv (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (Nat.cast_le.mpr (card_le_card (span_subset _ _ _)))
    (Nat.cast_le.mpr (card_le_card (span_subset _ _ _)))

omit [NeZero L] in
theorem touch_factor (hb : D.Built) (hQ : 1 ≤ Q)
    (ho : openings D s Q m F P c) (hρ : (F:ℝ)*Q ≤ ρ*(L:ℝ)^3) (hp : 0 ≤ ρ)
    (hR : 0 ≤ R) (ht : touchNoise D s Q m P c ≤ R^2)
    (hA : U ⊆ P) (hB : B ⊆ P) (hd : Disjoint U B)
    (hv : 0 < (#(mesh (D.run c) P):ℝ)) :
    |bridges D (spanUnion (D.run c) P U) (spanUnion (D.run c) P B) -
      touchDensity D P c * #(spanUnion (D.run c) P U) * #(spanUnion (D.run c) P B)| ≤
      4 * touchLoss P m R ρ := by
  rw [touch_union D hb hd]
  exact touch_factor_aux D hb hA hB hv (rowMean D s Q m P c)
    fun _ hI _ hJ => touch_rect D hb hQ ho hρ hp hR ht hI hJ

end Mott.Wind.Resolvent
