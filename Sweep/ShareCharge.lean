module

public import Sweep.PrefixMean

/-! # Controlling both probe moments by a single affine fourth-moment budget -/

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


variable {p : PairSettings} {V G B C : ℝ}


def sharedCost (L : ℕ) (W G Y : ℝ) :=
  (L:ℝ)^3 + fourthCost L W G Y / (L:ℝ)^3

theorem first_shared {Ω : Type} (P : Weighted Ω) (hp : P.total = 1)
    (q : Ω → ℝ) (h : P.eval (fun x => q x ^ 2) ≤ X) :
    P.eval q ≤ (L:ℝ)^3 + X / (L:ℝ)^3 := by
  have hl := pow_pos (Nat.cast_pos.mpr (NeZero.pos L) : (0:ℝ) < L) 3
  have ht (z) : q z ≤ (L:ℝ)^3 + ((L:ℝ)^3)⁻¹ * (q z^2) := by
    rw [inv_mul_eq_div,← sub_le_iff_le_add',le_div_iff₀ hl]
    linarith only [sq_nonneg (q z - (L:ℝ)^3),sq_nonneg (q z + (L:ℝ)^3)]
  refine (P.eval_mono fun z _ => ht z).trans ?_
  rw [Weighted.eval_add,P.const_eval hp,Weighted.eval_mul,inv_mul_eq_div]
  exact add_le_add le_rfl (div_le_div_of_nonneg_right h hl.le)

omit [NeZero L] in
theorem shared_charge (hw : 2 ≤ W) (f : ℝ) (Y : ℝ) :
    (W^25 * resource L f Y)^2 ≤ fourthCost L W ((f^2)^2) (Y^2) := by
  have hW : 0 ≤ W := by linarith
  have hv : resource L f Y ^ 2 ≤ 3 * (((L:ℝ)^3)^2 + (f^2)^2 + Y^2) := by
    unfold resource
    linarith only [sq_nonneg ((L:ℝ)^3 - f^2),sq_nonneg ((L:ℝ)^3-Y),sq_nonneg (f^2-Y)]
  have hh : 3 ≤ W^10 := by
    have ht := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hw 10
    linarith
  rw [mul_pow,← pow_mul,fourthCost,show (60:ℕ) = 25*2+10 by decide,pow_add,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hv.trans (mul_le_mul_of_nonneg_right hh (by positivity)))
    (by positivity)

theorem probes_shared (D : Switches ι α) (hb : D.Built) (hf : Embedded D s q₃)
    (hq : Crowded s Q) (h : Adequate u L Q m F η)
    (ho : Bound ((L:ℝ)^12) (((L:ℝ)^12)^18 * openingRisk D η s Q m F) 0)
    (j : Axis) (c : Toss ι) (hr : η ≤ r) (hp : 0 < r) (hu : r ≤ 1/2) :
    probesSquare D (uniformPins α hp hu) (q₃ j) ≤
      fourthCost L u.W ((flow (q₃ j) univ ^ 2)^2) (baseMass s q₃ (D.run c) ^ 2) := by
  have ht := crowded_card hq univ
  rw [card_univ] at ht
  have hz := openingRisk_nn D η s Q m F
  have hs := small_terms h.large (ht.trans h.size) h.density h.weight hz ho h.thin
  have hx := base_pos s q₃ (D.run c)
  have hL : (1:ℝ) ≤ L := by exact_mod_cast (NeZero.pos L : 1 ≤ L)
  refine le_trans ?_ ((h.allowed.probe ht hL _ (charge_pos _ _ _) hx
    (base_charge D hf hq c) hz hs).trans (shared_charge h.allowed.small _ _))
  rw [le_div_iff₀ (pow_pos h.positive _),mul_comm]
  refine (simple_charge D (uniformPins α hp hu) s q₃ j u.R h.usual.nonneg).trans ?_
  refine le_trans ?_ (fourth_all D hb hf hq h.usual j h.density hr hu h.levels h.dyadic
    h.small h.lower h.gain h.residual h.multiple)
  exact (le_add_of_nonneg_left (Weighted.eval_nonneg _ fun _ _ => sq_nonneg _)).trans
    (le_add_of_nonneg_right (billDiag_nn D _ _))

end Mott.Wind.Resolvent
