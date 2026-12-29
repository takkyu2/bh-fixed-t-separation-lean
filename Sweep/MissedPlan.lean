module

public import Sweep.MissedCost

/-! # Missed winding power at a denser marking rate than the auxiliary arc probes -/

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



structure GapSize (u : Cutoffs) (L m F H : ℕ) (η r : ℝ) : Prop where
  order : η ≤ r
  small : r ≤ 1/2
  time : u.N ≤ u.n
  span : 16*H^2+3 ≤ L
  positive : 1 ≤ H
  hold : m ≤ H^2
  lower : (H:ℝ) ≤ r*(L:ℝ)^3
  pmax : F ≤ L^3

omit [NeZero L] in
theorem GapSize.fits (hg : GapSize u L m F H η r) : (H:ℝ) ≤ (L:ℝ)^3 := by
  suffices H ≤ L^3 by exact_mod_cast this
  have := hg.span
  have := Nat.le_self_pow (by decide : 2 ≠ 0) H
  exact le_trans (by omega : H ≤ L) (Nat.le_self_pow (by decide) L)

theorem missed_plan (D : Switches ι α) (hb : D.Built) (hf : Embedded D s q₃)
    (hq : Crowded s Q) (h : Adequate u L Q m F η) (hg : GapSize u L m F H η r)
    (ho : Bound ((L:ℝ)^12) (((L:ℝ)^12)^18 * openingRisk D η s Q m F) 0)
    (j : Axis) (c : Toss ι) :
    missedPower D (uniformPins α (h.density.trans_le hg.order) hg.small) (q₃ j) ≤
      lowCost L H u.W (flow (q₃ j) univ ^ 2) (baseMass s q₃ (D.run c)) := by
  have ht := crowded_card hq univ
  rw [card_univ] at ht
  have hz := openingRisk_nn D η s Q m F
  have hm := small_terms h.large (ht.trans h.size) h.density h.weight hz ho h.thin
  have hh := h.density.trans_le hg.order
  have hη : η ≤ 1/2 := hg.order.trans hg.small
  let Z := resource L (flow (q₃ j) univ) (baseMass s q₃ (D.run c))
  have he : (L:ℝ)^3 ≤ Z := (Allowance.volume (W := u.W) (L := L)
    (flow (q₃ j) univ) (base_pos s q₃ (D.run c))).2.trans_eq (by rw [pow_zero,one_mul])
  have hn : (Fintype.card α:ℝ) ≤ u.W^25 * Z :=
    (h.allowed.slots ht (flow (q₃ j) univ) (base_pos s q₃ (D.run c)) |>.weaken
      (one_le_two.trans h.allowed.small) ((by positivity : 0 ≤ (L:ℝ)^3).trans he) (by decide : _ ≤ 25)).2
  have h₁ := openingRisk_nn D r s Q m F
  have h₂ := (mul_le_mul_of_nonneg_left (risk_decreases D hg.order s Q m F)
    (by positivity : 0 ≤ 2*48019^2*(Fintype.card α:ℝ)^5)).trans
      (small_miss h.large (ht.trans h.size) hz ho)
  refine (missed_control D hb hf hg.hold hg.positive h.usual.size.2.1 hg.span hh hg.small
    h.density hη h.levels h.dyadic j u.k F hn ?_).trans
    (h.allowed.miss h.density hh hg.positive hg.lower hg.time hg.pmax
      (hg.fits.trans he) hm.thin h₁ h₂)
  exact fun _ => fine_probes D hb hf hq h j c ht hm

end Mott.Wind.Resolvent
