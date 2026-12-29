module

public import Sweep.MomentPlan
public import Sweep.WitnessControlAll

/-! # Mean of the arc power at any finer probe density -/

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



theorem arc_aggregate {Ω : Type} (P : Weighted Ω) (hp : P.total = 1) (g : Ω → ℝ)
    (ha : 0 ≤ A) (h : P.eval (fun x => g x ^ 2) ≤ A^2) : P.eval g ≤ A := by
  let v := P.eval g
  have hm := P.eval_mono fun x _ =>
    (show 2*v*g x-v^2 ≤ g x ^ 2 by linarith only [sq_nonneg (v-g x)])
  rw [Weighted.eval_sub,Weighted.eval_mul,P.const_eval hp] at hm
  change 2*v*v-v^2 ≤ _ at hm
  have hv : v^2 ≤ A^2 := by linarith only [hm,h]
  exact le_of_sq_le_sq hv ha

omit [NeZero L] in
theorem Allowance.probe (h : Allowance W Q J m t n k R δ η κ L)
    (hn : (Fintype.card α:ℝ) ≤ Q*(L:ℝ)^3)
    (hL : 1 ≤ (L:ℝ)) (f : ℝ) (hx : 0 ≤ X) (hy : 0 ≤ Y)
    (hxy : X ≤ baseBudget L Q Y) (hΛ : 0 ≤ Λ) (hsmall : SmallTerms α η Λ k) :
    fourthBound α L Q J m t n k R δ f X η κ Λ / δ^2 ≤
      (W^25 * resource L f Y)^2 := by
  have h₁ := h.priced hn hL f hx hΛ hsmall
  have h₂ : Bound W (δ^2)⁻¹ 2 := by rw [← inv_pow]; exact h.inverse.raise 2
  have h₃ := (h.oriented f hx hy hxy).square
  have hw := one_le_two.trans h.small
  have ht := (h₁.divide h₂).weaken hw (sq_nonneg _) (by decide : _ ≤ 34)
  refine ht.2.trans ((mul_le_mul_of_nonneg_left h₃.2 (by positivity : 0 ≤ W^34)).trans_eq ?_)
  rw [← mul_assoc,← pow_add,mul_pow,← pow_mul]

def probesMean (D : Switches ι α) (S : Spray α) (q : α → ℝ) :=
  (blend ι S).eval (fun a => arcPower (D.run a.1) (marks a.2) q)

theorem fine_probes (D : Switches ι α) (hb : D.Built) (hf : Embedded D s q₃)
    (hq : Crowded s Q) (h : Adequate u L Q m F η) (j : Axis) (c : Toss ι)
    (ht : (Fintype.card α:ℝ) ≤ Q*(L:ℝ)^3)
    (hs : SmallTerms α η (openingRisk D η s Q m F) u.k)
    (hr : η ≤ r) (hp : 0 < r) (hu : r ≤ 1/2) :
    probesMean D (uniformPins α hp hu) (q₃ j) ≤
      u.W^25 * resource L (flow (q₃ j) univ) (baseMass s q₃ (D.run c)) := by
  let T := uniformPins α hp hu
  have hw := h.allowed.small
  have hx := base_pos s q₃ (D.run c)
  have hL : (1:ℝ) ≤ L := by exact_mod_cast (NeZero.pos L : 1 ≤ L)
  refine arc_aggregate _ (Weighted.paired_total _ (Coins.total _) (total T)) _
    (by unfold resource; positivity) (le_trans ?_ (h.allowed.probe ht hL _
      (charge_pos _ _ _) hx (base_charge D hf hq c) (openingRisk_nn _ _ _ _ _ _) hs))
  rw [le_div_iff₀ (pow_pos h.positive _),mul_comm]
  refine (simple_charge D T s q₃ j u.R h.usual.nonneg).trans ?_
  refine le_trans ?_ (fourth_all D hb hf hq h.usual j h.density hr hu h.levels h.dyadic
    h.small h.lower h.gain h.residual h.multiple)
  exact (le_add_of_nonneg_left (Weighted.eval_nonneg _ fun _ _ => sq_nonneg _)).trans
    (le_add_of_nonneg_right (billDiag_nn D _ _))

end Mott.Wind.Resolvent
