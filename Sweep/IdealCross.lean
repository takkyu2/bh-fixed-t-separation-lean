module

public import Sweep.PartialReflection

/-! # Exact vanishing of all off-diagonal winding terms in the ideal gas -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep

variable {L n : ℕ} {v g : ℝ}

namespace Bose

variable {X : Type} [Fintype X] {w : X → ℝ} {m j : ℕ}


variable {A B : Finset (Label L)} {σ : Perm L}

theorem change_self (A : Finset (Label L)) (w : Word L n) (i : Axis) :
    WC (changeWord A w) i A = -WC w i A := by
  rw [WC,WC,← sum_neg_distrib]
  refine sum_congr rfl fun j hj => ?_
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun a _ => ?_
  simp only [changeWord,Function.comp_apply]
  rcases w a with _|⟨e,l⟩
  · simp [changeEvent]
  by_cases h : j = l
  · subst l; simp [changeEvent,hj,reflect_cross]
  simp [changeEvent,h]

theorem change_other (hA : A ∈ cycles σ) (hB : B ∈ (cycles σ).erase A)
    (w : Word L n) (i : Axis) : WC (changeWord A w) i B = WC w i B := by
  obtain ⟨hne,hb⟩ := mem_erase.mp hB
  rw [WC,WC]
  refine sum_congr rfl fun j hj => sum_congr rfl fun a _ => ?_
  have hn : j ∉ A := by
    intro ha
    apply hne
    rw [← Mott.Wind.fiber hA] at ha
    rw [← Mott.Wind.fiber hb] at hj
    exact (mem_filter.mp hj).2.symm.trans (mem_filter.mp ha).2
  simp only [changeWord,Function.comp_apply]
  rcases w a with _|⟨e,l⟩
  · rfl
  by_cases h : j = l
  · subst l; simp [changeEvent,hn]
  simp [changeEvent,h]

theorem ideal_orthogonal (hA : A ∈ cycles σ) (hB : B ∈ (cycles σ).erase A)
    (v : ℝ) (i : Axis) (n : ℕ) :
    (∑ y : Config L × Word L n, mass v 0 (σ,y) *
      ((WC y.2 i A:ℝ) * WC y.2 i B)) = 0 := by
  let e : Equiv.Perm (Config L × Word L n) :=
    (config_twice A).toPerm.prodCongr (word_twice A).toPerm
  let f := fun y : Config L × Word L n => mass v 0 (σ,y) *
      ((WC y.2 i A:ℝ) * WC y.2 i B)
  have he : (∑ y, f y) = -(∑ y, f y) := by
    conv_lhs => rw [← Equiv.sum_comp e]
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun y _ => ?_
    change mass v 0 (σ,changeConfig A y.1,changeWord A y.2) *
      ((WC (changeWord A y.2) i A:ℝ) * WC (changeWord A y.2) i B) = _
    rw [changed_mass hA,change_self,change_other hA hB,Int.cast_neg,neg_mul,mul_neg]
  change (∑ y, f y) = 0
  linarith only [he]

theorem ideal_cross (v : ℝ) (i : Axis) (L : ℕ) : J v 0 i L = 0 := by
  unfold J
  refine Eq.trans (tsum_congr (g := fun _ : ℕ => (0:ℝ)) ?_) tsum_zero
  intro n
  rw [Fintype.sum_prod_type]
  refine sum_eq_zero fun σ _ => ?_
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun A hA => ?_
  rw [sum_comm]
  exact sum_eq_zero fun B hB => ideal_orthogonal hA hB v i n

theorem ideal_individual (hv : 0 ≤ v) (i : Axis) (L : ℕ) :
    I v 0 i L = total v 0 i L := by
  simpa only [ideal_cross,add_zero] using all_split hv (le_refl 0) i L


end Bose
end Sweep
