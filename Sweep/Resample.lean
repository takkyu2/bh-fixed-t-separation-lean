module

public import Sweep.Bits

/-! # Resampling all unexamined coordinates after a finite exploration -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Sweep.Bits
set_option synthInstance.maxSize 512

variable {E : Type} [DecidableEq E] {w : E → ℝ} {D A B : Finset E} {z : E}
  {f g : Finset E → ℝ}

variable {T : Type} [Fintype T] [DecidableEq T]

theorem resample [Fintype E] (w : E → ℝ) (scan : Finset E → T) (seen : T → Finset E)
    (h : ∀ C D, (∀ e ∈ seen (scan C), e ∈ C ↔ e ∈ D) → scan C = scan D)
    (G : T → Finset E → ℝ) (hg : ∀ t, Reads (seen t)ᶜ (G t)) :
    avg w univ (fun C => G (scan C) C) =
      avg w univ (fun C => avg w univ (G (scan C))) := by
  let χ (t : T) (C : Finset E) : ℝ := if t = scan C then 1 else 0
  have hm (t : T) : Reads (seen t) (χ t) := by
    intro C D he
    have heq : t = scan C ↔ t = scan D := by
      constructor
      · rintro rfl
        exact h C D he
      rintro rfl
      exact h D C (fun e hi => (he e hi).symm)
    simp only [χ,heq]
  have hl (C : Finset E) : G (scan C) C = ∑ t, χ t C * G t C := by
    simp [χ,ite_mul]
  have hr (C : Finset E) : avg w univ (G (scan C)) =
      ∑ t, χ t C * avg w univ (G t) := by
    simp [χ,ite_mul]
  rw [funext hl,funext hr,avg_sum _ _ _ (fun t C => χ t C * G t C),
    avg_sum _ _ _ (fun t C => χ t C * avg w univ (G t))]
  refine sum_congr rfl fun t _ => ?_
  rw [avg_right,independent _ _ (hm t) (hg t) disjoint_compl_right]

theorem avg_mono_size (hw : Valid w) (h : A ⊆ B) (hf : Monotone f) :
    avg w A f ≤ avg w B f := by
  induction B using Finset.strongInductionOn with
  | _ B ih =>
    by_cases hh : B = A
    · rw [hh]
    obtain ⟨z,hz,ha⟩ := exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨h,Ne.symm hh⟩)
    have hs : A ⊆ B.erase z := subset_erase.mpr ⟨h,ha⟩
    have hm : avg w (B.erase z) f ≤ avg w (B.erase z) (fun C => f (insert z C)) :=
      avg_le hw fun _ _ => hf (subset_insert _ _)
    refine (ih _ (erase_ssubset hz) hs).trans ?_
    conv_rhs => rw [← insert_erase hz,toss _ (notMem_erase _ _)]
    nlinarith only [mul_le_mul_of_nonneg_left hm (hw z).1]

theorem param_mono {w' : E → ℝ} (hw : Valid w) (hw' : Valid w')
    (he : ∀ z ∈ D, w z ≤ w' z) (hf : Monotone f) :
    avg w D f ≤ avg w' D f := by
  induction D using Finset.induction_on generalizing f with
  | empty => rw [empty,empty]
  | @insert z D hz ih =>
    have h : ∀ e ∈ D, w e ≤ w' e := fun e he' => he e (mem_insert_of_mem he')
    have hm : avg w D f ≤ avg w D (fun C => f (insert z C)) :=
      avg_le hw fun _ _ => hf (subset_insert _ _)
    rw [toss _ hz,toss _ hz]
    refine le_trans ?_ (add_le_add
      (mul_le_mul_of_nonneg_left (ih h hf) (sub_nonneg.mpr (hw' z).2))
      (mul_le_mul_of_nonneg_left (ih h (fun _ _ h' => hf (insert_subset_insert z h'))) (hw' z).1))
    nlinarith only [mul_nonneg (sub_nonneg.mpr (he z (mem_insert_self _ _))) (sub_nonneg.mpr hm)]

end Sweep.Bits
