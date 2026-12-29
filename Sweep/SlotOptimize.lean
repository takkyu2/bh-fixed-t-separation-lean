module

public import Sweep.SlotWedge
public import Sweep.FourthResult
public import Sweep.MacroSum

/-! # Optimizing the auxiliary mark count for each cutoff -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep

variable {L n : ℕ} {v g : ℝ}


theorem slot_opt {A ξ X : ℝ} {P : ℕ} (hL : 4 ≤ L) (hp : 1 ≤ P)
    (ha : 1 ≤ A) (hx : X ≤ A) (hξ : 0 ≤ ξ)
    (h : ∀ H : ℕ, 1 ≤ H → 16*H^2+3 ≤ L → P ≤ H → ξ*P*H ≤ 1/2 → X*H ≤ P) :
    X ≤ 16*A*(P:ℝ)^2*((Real.sqrt L)⁻¹+ξ) := by
  let t := (Real.sqrt L)⁻¹+ξ
  let d := 8*(P:ℝ)*t
  have hL' : (4:ℝ) ≤ L := by exact_mod_cast hL
  have hp' : (1:ℝ) ≤ P := by exact_mod_cast hp
  have hl : (0:ℝ) < L := by linarith
  have ht : 0 < t := by unfold t; positivity
  have hd : 0 < d := by unfold d; positivity
  let H := ⌊1/d⌋₊
  have hu := (le_div_iff₀ hd).mp (Nat.floor_le (show 0 ≤ 1/d by positivity))
  have hb := (div_lt_iff₀ hd).mp (Nat.lt_floor_add_one (1/d))
  change (H:ℝ)*d ≤ 1 at hu
  change 1 < ((H:ℝ)+1)*d at hb
  by_cases hm : P ≤ H
  · have hn : (1:ℝ) ≤ H := by exact_mod_cast hp.trans hm
    have hw : 8*(H:ℝ) ≤ Real.sqrt L := by
      have hr := Real.sqrt_pos.mpr hl
      rw [← div_le_one hr,div_eq_mul_inv]
      refine le_trans ?_ hu
      unfold d
      have hm := mul_le_mul hp' (le_add_of_nonneg_right hξ :
        (Real.sqrt L)⁻¹ ≤ t) (by positivity) (by positivity)
      linarith only [mul_le_mul_of_nonneg_left hm (by positivity : (0:ℝ) ≤ 8*H)]
    have hv : 16*H^2+3 ≤ L := by
      have hs := pow_le_pow_left₀ (by positivity) hw 2
      rw [Real.sq_sqrt hl.le] at hs
      exact_mod_cast (show 16*(H:ℝ)^2+3 ≤ L by linarith only [hs,hL'])
    have hy : ξ*P*H ≤ 1/2 := by
      unfold d t at hu
      linarith only [hu,show (0:ℝ) ≤ H*(P:ℝ)*(Real.sqrt L)⁻¹ by positivity]
    have hh := h H (hp.trans hm) hv hm hy
    have hz : 1 ≤ 2*H*d := by linarith only [hb,mul_le_mul_of_nonneg_right hn hd.le]
    apply le_of_mul_le_mul_right _ (zero_lt_one.trans_le hn)
    refine hh.trans ?_
    have ho := mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le ha hz)
      (Nat.cast_nonneg (α:=ℝ) P)
    unfold d t at ho
    linarith only [ho]
  have hm' : (H:ℝ)+1 ≤ P := by exact_mod_cast (show H+1 ≤ P by omega)
  have hf := hb.le.trans (mul_le_mul_of_nonneg_right hm' hd.le)
  have hw : 1 ≤ 2*(P:ℝ)*d := by linarith
  have he := le_mul_of_one_le_right (zero_le_one.trans ha) hw
  unfold d t at he
  linarith only [hx,he]

theorem slot_part (hv : 0 ≤ v) (hg : 0 ≤ g) (i : Axis) (ρ : ℝ) (L : ℕ) :
    0 ≤ macroI v g ρ i L ∧ macroI v g ρ i L ≤ I v g i L := by
  refine ⟨?_,hasSum_le (fun n => ?_) (Kernel.macro_sum hv hg ρ i L) (Kernel.energy_sum hv hg i L)⟩
  · exact tsum_nonneg fun n => sum_nonneg fun h _ => mul_nonneg (mass_nonneg hv hg h)
      (Kernel.macro_bounds ρ 0 i h).1
  exact sum_le_sum fun h _ => mul_le_mul_of_nonneg_left (Kernel.macro_bounds ρ 0 i h).2
    (mass_nonneg hv hg h)

end Sweep
