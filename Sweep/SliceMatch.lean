module

public import Sweep.SliceGap

/-! # The common part of two good record distributions -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Weighted
set_option synthInstance.maxSize 512


variable {Ω Ξ A : Type} {P : Weighted Ω} {Q : Weighted Ξ} {W : Weighted A}
  {Z : Ω → A} {Y : Ξ → A} {G : Ω → Prop} {H : Ξ → Prop} {z : A} {b : ℝ}


def commonPart (P : Weighted Ω) (Q : Weighted Ξ) (Z : Ω → A) (Y : Ξ → A)
    (G : Ω → Prop) (H : Ξ → Prop) (D : Finset A) : Weighted A where
  dom := D
  w z := min (P.portionAt Z G z) (Q.portionAt Y H z)
  nonneg _ _ := le_min (portion_nonneg _ _ _ _) (portion_nonneg _ _ _ _)

theorem common_total (P : Weighted Ω) (Q : Weighted Ξ) (Z : Ω → A) (Y : Ξ → A)
    (G : Ω → Prop) (H : Ξ → Prop) (D : Finset A) :
    ∃ E : Finset A, E ⊆ D ∧
      (commonPart P Q Z Y G H D).total =
      P.event (fun x => G x ∧ Z x ∈ E) + Q.event (fun y => H y ∧ Y y ∈ D \ E) := by
  let E := D.filter fun z => P.portionAt Z G z ≤ Q.portionAt Y H z
  have hE : E ⊆ D := filter_subset _ _
  refine ⟨E,hE,?_⟩
  rw [← sum_portion,← sum_portion]
  simp only [total,commonPart]
  rw [← sum_sdiff hE (f:=fun z => min (P.portionAt Z G z) (Q.portionAt Y H z)),add_comm]
  refine congrArg₂ (· + ·) (sum_congr rfl (fun z hz => min_eq_left (mem_filter.mp hz).2))
    (sum_congr rfl fun z hz => min_eq_right (le_of_not_ge ?_))
  exact fun h => (mem_sdiff.mp hz).2 (mem_filter.mpr ⟨(mem_sdiff.mp hz).1,h⟩)

theorem panels {e f g : ℝ} (hp : P.total = 1)
    (hG : P.event (fun x => ¬G x) ≤ e) (hH : Q.event (fun y => ¬H y) ≤ f)
    (h : ∀ D : Finset A, P.event (fun x => Z x ∈ D) ≤ Q.event (fun y => Y y ∈ D) + g) :
    ∃ W : Weighted A, Panel P Z G W ∧ Panel Q Y H W ∧ 1 - W.total ≤ e + f + g := by
  let D := P.dom.image Z
  let W := commonPart P Q Z Y G H D
  have he : ∀ z ∈ W.positive.dom, 0 < W.positive.w z :=
    fun z hz => lt_of_le_of_ne (W.nonneg _ (mem_filter.mp hz).1) (mem_filter.mp hz).2.symm
  refine ⟨W.positive,⟨he,fun _ _ => min_le_left _ _⟩,⟨he,fun _ _ => min_le_right _ _⟩,?_⟩
  rw [positive_total]
  obtain ⟨E,hE,hs⟩ := P.common_total Q Z Y G H D
  have h₁ : P.total ≤ P.event (fun x => G x ∧ Z x ∈ E) +
      P.event (fun x => Z x ∈ D \ E) + P.event (fun x => ¬G x) := by
    rw [← one_mul P.total,← eval_const,event_flag,event_flag,event_flag,← eval_add,← eval_add]
    refine P.eval_mono fun x hx => ?_
    have hd : Z x ∈ D := mem_image_of_mem Z hx
    by_cases hg : G x
    · by_cases he : Z x ∈ E
      · rw [flag_one ⟨hg,he⟩]
        exact (le_add_of_nonneg_right (flag_nonneg _)).trans (le_add_of_nonneg_right (flag_nonneg _))
      rw [flag_one (show Z x ∈ D \ E from mem_sdiff.mpr ⟨hd,he⟩)]
      exact (le_add_of_nonneg_left (flag_nonneg _)).trans (le_add_of_nonneg_right (flag_nonneg _))
    rw [flag_one hg]
    exact le_add_of_nonneg_left (add_nonneg (flag_nonneg _) (flag_nonneg _))
  have h₂ : Q.event (fun x => Y x ∈ D \ E) ≤ Q.event (fun x => H x ∧ Y x ∈ D \ E) +
      Q.event (fun y => ¬H y) :=
    (Q.event_mono (fun y _ hy => show H y ∧ Y y ∈ D \ E ∨ ¬H y from
      (Classical.em (H y)).imp (fun hh => ⟨hh,hy⟩) id)).trans (Q.event_or _ _)
  change 1 - (commonPart P Q Z Y G H D).total ≤ _
  rw [hs]
  linarith only [hp,h₁,h₂,h (D \ E),hG,hH]

end Mott.Weighted
