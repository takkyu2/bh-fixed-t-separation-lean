module

public import Sweep.ReadBox
public import Sweep.JointBox
public import Winding.Assemble

/-! # One clock for both orientations of every translated chart -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott.Wind
set_option synthInstance.maxSize 512

open BoxGrid Chime Atlas

open Filter Schedule
set_option exponentiation.threshold 200000

namespace ScaleChoice
variable {H L b g u z y B K j a n d N M C S R v t T k : ℕ}
  {q σ s ε γ r D : ℝ} {ℓ : Layout H}

variable {Y Z m : ℕ}

theorem twin_fit (h : Radix b g σ) :
    ∀ᶠ j : ℕ in atTop, ∃ K v z H R B, Fit b g K (factor b*j) v z H R B (2^j) σ ∧
      2*(factor b*(100003+3*v)+32768) ≤ K ∧ 2*(200000+3*v) ≤ K := by
  let v := g*100010
  let K := 2*(200000+3*v+factor b*(100003+3*v)+32768)
  obtain ⟨t,ht⟩ := eventually_atTop.mp (bigger_sizing h (rfl : v = g*100010)
    (by unfold K; omega : 200000+3*v ≤ K))
  filter_upwards [eventually_ge_atTop t,eventually_ge_atTop 100000,
    eventually_ge_atTop (2*b^12),bounds (factor b) b K σ] with j hj hh hb hm
  have hs := ht (factor b*j) (hj.trans (Nat.le_mul_of_pos_left _ (factor_pos _)))
  refine ⟨K,v,_,_,_,_,⟨hs,?_,by unfold K; omega,hh.trans (below_binary _),
    hb.trans (below_binary _),hm.1,?_⟩,Nat.mul_le_mul_left 2 (by
      rw [add_assoc]; exact Nat.le_add_left _ _),Nat.mul_le_mul_left 2
      (Nat.le_add_right _ _ |>.trans (Nat.le_add_right _ _))⟩
  · rw [← pow_mul,Nat.mul_comm]
  rw [Nat.cast_pow,Nat.cast_ofNat]
  exact hm.2

theorem twice_economical (hy : 16777216*(B+1) ≤ Y) (hz : Y^16 ≤ Z) :
    2*((B:ℝ)+1) * precision Z ≤ 2*allowance Y*(1/8) := by
  have hi : 0 < Y := by omega
  have hj : 0 < Z := (pow_pos hi 16).trans_le hz
  have hh : 16777216*(B+1)*Y^12 ≤ Z := calc
    _ ≤ Y*Y^12 := Nat.mul_le_mul_right _ hy
    _ = Y^13 := (pow_succ' _ _).symm
    _ ≤ _ := (Nat.pow_le_pow_right hi (by decide : 13 ≤ 16)).trans hz
  have hx : (16777216:ℝ)*((B:ℝ)+1)*(Y:ℝ)^12 ≤ Z := by exact_mod_cast hh
  have h₀ : 0 ≤ ((B:ℝ)+1)*(Y:ℝ)^12 := by positivity
  unfold precision allowance attempts
  rw [Nat.cast_pow]
  field_simp; linarith only [h₀,hx]


namespace Fit
variable (h : Fit b g K t v z H R B y σ)
include h

theorem payment (hj : j < chartCount b) :
    Transfer B (precision (unitAt b y (2*j))) (allowance (unitAt b y (2*(j+1)))) := by
  have ha := next_unit_full (b := b) (j := 2*j) (by omega) y
  have hb := next_unit_full (b := b) (j := 2*j+1) (by omega) y
  rw [show 2*j+1+1 = 2*(j+1) by omega] at hb
  have hp := h.y_pos.trans_le (lower_unit b y (2*j+1))
  have hm := (h.fine (lower_unit b y (2*j+1)))
  refine ⟨precision (unitAt b y (2*j+1)),⟨hm.pos.le,hm.small.trans (by norm_num)⟩,?_,
    twice_economical (h.small.trans (lower_unit _ _ _)) hb.le⟩
  rw [precision,precision,_root_.one_div_pow,← Nat.cast_pow]
  exact one_div_le_one_div_of_le (by positivity) (Nat.cast_le.mpr
    ((Nat.pow_le_pow_right hp (by decide : 4 ≤ 16)).trans_eq ha))

theorem half_counts (hk : 2*(factor b*(100003+3*v)+32768) ≤ K) (hr : Rows z M) (hy : y ≤ Y) :
    (options M H B K:ℝ) * (precision Y)^(K/2) ≤ (precision Y)^32768 := by
  have hm : options M H B K ≤ Y^(factor b * (100003+3*v)) := by
    rw [pow_mul]
    refine (h.size.options_le hr).trans (Nat.pow_le_pow_left ?_ _)
    rw [h.hierarchy]
    exact Nat.pow_le_pow_left hy _
  exact charge_power (by exact_mod_cast (h.y_pos.trans_le hy) : (1:ℝ) ≤ Y)
    (by exact_mod_cast hm : (options M H B K:ℝ) ≤ (Y:ℝ)^(factor b * (100003+3*v)))
    ((Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr (by rw [Nat.mul_comm]; exact hk))

theorem thin (he : n ≤ d) :
    ThinRim (h.size.layout.resize he) (precision z) := by
  have hh : (6*B)*z ≤ H := by
    refine (Nat.mul_le_mul_right z (show 6*B ≤ z by have := h.size.small_drift; omega)).trans ?_
    rw [h.size.side,← sq]
    exact Nat.pow_le_pow_right h.size.pos (by have := h.size.high; omega)
  change (6:ℝ)*B ≤ (1/(z:ℝ))*H
  rw [one_div,inv_mul_eq_div,le_div_iff₀ h.size.realpos]
  exact_mod_cast hh

theorem depth (hr : Rows z M) (he : n ≤ d) :
    DeepTile M (h.size.layout.resize he) (H/2) := by
  have ha : 100 ≤ z := by have := h.size.size; omega
  have hh : z^100002 * z ≤ H := by
    rw [h.size.side,← pow_succ]
    exact Nat.pow_le_pow_right h.size.pos (by have := h.size.high; omega)
  have hp := ha.trans (Nat.le_self_pow (by decide : 100002 ≠ 0) z)
  have hb := h.size.small_drift
  have hm : M * (33*B) ≤ H :=
    (Nat.mul_le_mul ((Nat.le_succ M).trans hr.upper) hb).trans hh
  rw [← Nat.mul_left_comm] at hm
  have hn := (Nat.mul_le_mul_left 100 hb).trans ((Nat.mul_le_mul_right z hp).trans hh)
  have := h.size.height
  change M*B+100*B ≤ H/8 ∧ _
  exact ⟨by omega,by omega,le_rfl⟩

end Fit
end ScaleChoice
end Mott.Wind

