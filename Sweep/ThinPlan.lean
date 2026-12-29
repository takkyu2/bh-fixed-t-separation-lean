module

public import Sweep.ThinLaw

/-! # The fourth moment budget also controls the integrated signed trace -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Wind.Resolvent
set_option synthInstance.maxSize 512


open Sweep.Chain TestSet Spray Mott.Wind.Scale
variable {α ι : Type} [Fintype α] [Fintype ι] [DecidableEq ι]
variable {L Q J N m t n k F H : ℕ} {η r W δ Z A f X Y R κ Λ : ℝ}
variable [NeZero L] {u : Cutoffs} {s : α → Site L} {q₃ : Axis → α → ℝ}



omit [NeZero L] in
theorem Allowance.retained (h : Allowance W Q J m t n k R δ η κ L)
    (hn : (Fintype.card α:ℝ) ≤ Q*(L:ℝ)^3)
    (hL : 1 ≤ (L:ℝ)) (f : ℝ) (hx : 0 ≤ X) (hy : 0 ≤ Y)
    (hxy : X ≤ baseBudget L Q Y) (hΛ : 0 ≤ Λ) (hsmall : SmallTerms α η Λ k) :
    fourthBound α L Q J m t n k R δ f X η κ Λ ≤
      fourthCost L W ((f^2)^2) (Y^2) := by
  have h₁ := h.priced hn hL f hx hΛ hsmall
  have h₃ := (h.oriented f hx hy hxy).square
  have hw := one_le_two.trans h.small
  let U := ((L:ℝ)^3)^2 + (f^2)^2 + Y^2
  have hu : Tier W U (resource L f Y ^ 2) 1 := by
    refine ⟨sq_nonneg _,?_⟩
    apply le_trans _ (mul_le_mul_of_nonneg_right h.three.2 (by unfold U; positivity))
    unfold resource U
    linarith only [sq_nonneg ((L:ℝ)^3 - f^2),sq_nonneg ((L:ℝ)^3-Y),sq_nonneg (f^2-Y)]
  have ht := h₁.weaken hw (sq_nonneg _) (by decide : _ ≤ 43)
  refine ht.2.trans ((mul_le_mul_of_nonneg_left h₃.2 (by positivity : 0 ≤ W^43)).trans ?_)
  rw [← mul_assoc,← pow_add]
  exact (Tier.scale (show Bound W (W^(43+8*2)) (43+8*2) from ⟨by positivity,le_rfl⟩) hu).2

def driftCost (L Q m H : ℕ) (u : Cutoffs) (V G X Y : ℝ) :=
  2 * lowCost L H u.W V X + 2 * V +
    2 * traceLoss L Q u.J u.N m u.R (fourthCost L u.W G Y) + 2

theorem drift_plan (D : Switches ι α) (hb : D.Built) (hf : Embedded D s q₃)
    (hq : Crowded s Q) (h : Adequate u L Q m F η) (hg : GapSize u L m F H η r)
    (ho : Bound ((L:ℝ)^12) (((L:ℝ)^12)^18 * openingRisk D η s Q m F) 0)
    (j : Axis) (c : Toss ι) :
    let T := uniformPins α (h.density.trans_le hg.order) hg.small
    let V := flow (q₃ j) univ ^ 2
    let X := baseMass s q₃ (D.run c)
    currentSquare D T (q₃ j) ≤ driftCost L Q m H u V (V^2) X (X^2) := by
  intro T V X
  have ht := crowded_card hq univ
  rw [card_univ] at ht
  have hz := openingRisk_nn D η s Q m F
  have hm := small_terms h.large (ht.trans h.size) h.density h.weight hz ho h.thin
  have hh := h.density.trans_le hg.order
  have hL : (1:ℝ) ≤ L := by exact_mod_cast (NeZero.pos L : 1 ≤ L)
  have he := (risk_cost D T (fun _ => rfl) h.density hg.order hg.small s Q m F).1.trans hm.base
  have hb' := fourth_all D hb hf hq h.usual j h.density hg.order hg.small h.levels h.dyadic
    h.small h.lower h.gain h.residual h.multiple
  have hy : retainedFourth D T (quartModes s q₃ u.R j h.usual.nonneg) ≤
      fourthCost L u.W (V^2) (X^2) := by
    refine le_trans ?_ (hb'.trans (h.allowed.retained ht hL _ (charge_pos _ _ _) (base_pos _ _ _)
      (base_charge D hf hq c) hz hm))
    exact (le_add_of_nonneg_right (Weighted.eval_nonneg _ fun _ _ => sq_nonneg _)).trans
      (le_add_of_nonneg_right (billDiag_nn D _ _))
  refine (drift_mean D T (covers_all _ _ _) hb (fun _ => rfl) hh hg.small hf hq h.usual j).trans ?_
  exact add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left
    (missed_plan D hb hf hq h hg ho j c) zero_le_two) le_rfl)
    (mul_le_mul_of_nonneg_left (traceLoss_mono _ _ _ _ _ _ hy) zero_le_two))
    (mul_le_of_le_one_right zero_le_two he)

end Mott.Wind.Resolvent
