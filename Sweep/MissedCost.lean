module

public import Sweep.MissedRisk

/-! # An affine cost with a tunable denominator for missed displacements -/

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



def lowCost (L H : ℕ) (W G Y : ℝ) :=
  W^60/H * ((L:ℝ)^3 + G + Y)

theorem lowCost_pos (L H : ℕ) (W : ℝ) (hx : 0 ≤ X) (hy : 0 ≤ Y) :
    0 ≤ lowCost L H W X Y := by unfold lowCost; positivity

theorem lowCost_eval {Ω : Type} (P : Weighted Ω) (hp : P.total = 1)
    (L H : ℕ) (W : ℝ) (G Y : Ω → ℝ) :
    P.eval (fun z => lowCost L H W (G z) (Y z)) =
      lowCost L H W (P.eval G) (P.eval Y) := by
  simp only [lowCost,Weighted.eval_mul,Weighted.eval_add,P.const_eval hp]

theorem lowCost_mono (L H : ℕ) (W : ℝ) {x y : ℝ} (hx : x ≤ X) (hy : y ≤ Y) :
    lowCost L H W x y ≤ lowCost L H W X Y := by unfold lowCost; gcongr

omit [NeZero L] in
theorem Allowance.miss (h : Allowance W Q J m t n k R δ η κ L)
    (he : 0 < η) (hp : 0 < r) (hh : 1 ≤ H) (hr : (H:ℝ) ≤ r * (L:ℝ)^3)
    (hn : N ≤ n) (hf : F ≤ L^3) (hz : (H:ℝ) ≤ Z)
    (hk : thinError α k ≤ 1) (hΛ : 0 ≤ Λ) (hs : 2*48019^2*(Fintype.card α:ℝ)^5*Λ ≤ 1) :
    missPrice α L Q N H n k F r η (W^25*Z) Λ ≤ W^60 / H * Z := by
  have ht : (0:ℝ) < H := by exact_mod_cast hh
  have h₀ : 1 ≤ Z/H := (one_le_div ht).mpr hz
  have h₁ := zero_le_one.trans h₀
  have hw := one_le_two.trans h.small
  have hw' := zero_le_one.trans hw
  have h₂ := Bound.one zero_le_two h.small
  have h₃ := Bound.one (by norm_num : (0:ℝ) ≤ 9) (show 9 ≤ W by linarith only [h.big])
  have h₄ := Bound.one (Nat.cast_nonneg _) h.levels
  have h₅ := Bound.one (by positivity : 0 ≤ (F:ℝ)*η)
    (show (F:ℝ)*η ≤ W by
      rw [mul_comm]
      exact (mul_le_mul_of_nonneg_left (by exact_mod_cast hf : (F:ℝ) ≤ (L:ℝ)^3) he.le).trans
        (by simpa using h.probes.2))
  have h₆ := h₅.add (Bound.zero zero_le_one le_rfl W) h.small
  have h₇ := Tier.base (thinError_pos k) (hk.trans h₀) W
  have h₈ := Tier.base (by positivity) (hs.trans h₀) W
  have hA : Tier W (Z/H) (returnFee L Q N H r * (W^25*Z)) 38 := by
    have hb := (h.return_bound hp hh hr hn).mul (show Bound W (W^25) 25 from ⟨by positivity,le_rfl⟩)
    have hZ := ht.trans_le hz
    refine ⟨mul_nonneg (returnFee_nonneg _ _ _ _ hp.le) (by positivity),?_⟩
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hb.2 h₁)
    field_simp
  have hB := (Tier.scale (h₂.mul h.thinning) hA).add h₇ h.small h₁
  have hC := Tier.scale h₄ ((Tier.scale h.thinning hA).add h₇ h.small h₁)
  have hD := Tier.scale h₃ (hB.add hC h.small h₁)
  have hE := (Tier.scale h₆ hD).add h₈ h.small h₁
  rw [div_mul_eq_mul_div,mul_div_assoc]
  exact (hE.weaken hw h₁ (by decide : _ ≤ 60)).2

end Mott.Wind.Resolvent
