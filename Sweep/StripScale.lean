module

public import Sweep.StripArea
public import Sweep.Timing
public import Mott.ClockOutlook
public import Mott.ClockBase
public import Mott.ClockSheet

/-! # Parameters for an interior strip, chosen before its exterior length -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott
set_option synthInstance.maxSize 512

variable {E U Ω : Type} {n m k L : ℕ}


open Filter Chime BoxGrid Atlas
namespace Schedule

variable {b g H K a R B j k₀ M C S t v : ℕ} {σ s : ℝ}
variable {z : ℕ}

set_option exponentiation.threshold 200000

theorem open_sizing (h : Radix b g σ) :
    ∀ᶠ t : ℕ in atTop, ∃ K v z H R B, Sizing b g K t v z H R B σ ∧ 2*(200000+3*v) ≤ K := by
  let v := g*100010
  let K := 2*(200000+3*v)
  filter_upwards [eventually_ge_atTop 100000,eventually_ge_atTop (128*exponent v K),
    eventually_ge_atTop (2^48),eventually_ge_atTop (48*(tolerance K)^2),
    eventually_ge_atTop (54*K),eventually_ge_atTop (2*b^6),local_bound,option_bound K,
    expense_bound b K σ] with t ht he hw hd hr hf hs ho hc
  exact ⟨K,v,2^t,(2^t)^v,span t,drift t,⟨h,rfl,by unfold v; have := h.large; omega,
    by unfold K; omega,ht,he,hw,hd,hr,rfl,hf.trans (below_binary _),rfl,rfl,rfl,hs,ho,by simpa only [Nat.cast_pow,Nat.cast_ofNat] using hc⟩,le_rfl⟩

namespace Sizing
variable (h : Sizing b g K t v z H R B σ)
include h

theorem both_cost (hr : Rows z M) :
    Real.exp (2*(8194*t)) *
      Programme.error (3*H) (M+1) R (R*z^20) (1024*t) (tolerance K) (t^2)
        (1/(z:ℝ)^140000) ≤ 1/4 := by
  have hz := h.realpos
  have hm : (↑(M+1:ℕ):ℝ) ≤ (z:ℝ)^100002 := by exact_mod_cast hr.upper
  have he : Real.exp (2*(8194*t)) * ↑(M+1:ℕ) * 3 ≤ (z:ℝ)^132779 := by
    have hh : (3:ℝ) ≤ z := by linarith only [h.large]
    refine (mul_le_mul (mul_le_mul h.penalty hm (by positivity) (by positivity))
      hh (by norm_num) (by positivity)).trans_eq ?_
    rw [← pow_add,← pow_succ]
  rw [Programme.error,← mul_assoc]
  have hs := add_le_add (add_le_add h.pace_error h.detour_error) h.backward_error
  refine (mul_le_mul_of_nonneg_left hs (by positivity)).trans ?_
  rw [show (1/(z:ℝ))^150000+(1/(z:ℝ))^150000+(1/(z:ℝ))^150000 =
    3*(1/(z:ℝ))^150000 by ring,← mul_assoc]
  have hh := charge_power h.one he (by decide : 132779+1 ≤ 150000)
  rw [pow_one] at hh
  exact hh.trans (h.tiny.trans (by norm_num))


theorem wide_tile : 2048*B ≤ H := by
  have ha : 2048 ≤ z := by have := h.size; omega
  refine (Nat.mul_le_mul ha (show B ≤ z by have := h.small_drift; omega)).trans ?_
  rw [h.side,← sq]
  exact Nat.pow_le_pow_right h.pos (by have := h.high; omega)

theorem double_rows (hr : Rows z M) : 2*((z^66000)+(z^16)) ≤ M := by
  suffices hh : 2*((z^66000)+(z^16)) < M+1 by omega
  have hs := Nat.pow_le_pow_right h.pos (by decide : 16 ≤ 66000)
  have hu : 4 ≤ z := by have := h.size; omega
  calc
    _ ≤ 4*z^66000 := by omega
    _ ≤ z*z^66000 := Nat.mul_le_mul_right _ hu
    _ = z^66001 := by rw [← pow_succ']
    _ < z^99999 := Nat.pow_lt_pow_right h.two (by decide)
    _ ≤ _ := hr.lower

theorem doubled (hr : Rows z M) (hk : 2*(200000+3*v) ≤ K) :
    (options M H B K:ℝ) * (1/(z:ℝ))^(K/2) ≤ (1/(z:ℝ))^32768 :=
  charge_power h.one (by exact_mod_cast h.options_le hr : (options M H B K:ℝ) ≤
      (z:ℝ)^(100003+3*v)) (by omega)

end Sizing
end Schedule

theorem split_period {u s : ℝ} (hu : 0 < u) (hs : u ≤ s) :
    ∃ k : ℕ, 0 < k ∧ ∃ t ∈ Set.Icc u (2*u), s = k*t := by
  have hf : 1 ≤ s/u := (le_div_iff₀ hu).mpr (by simpa)
  let k := ⌊s/u⌋₊
  have hk : 1 ≤ k := Nat.le_floor (by simpa)
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hp : 0 < (k:ℝ) := by linarith
  refine ⟨k,hk,s/k,⟨(le_div_iff₀ hp).mpr ?_,(div_le_iff₀ hp).mpr ?_⟩,by field_simp⟩
  · rw [mul_comm]
    exact (le_div_iff₀ hu).mp (Nat.floor_le (by linarith))
  have h' : s < ((k:ℝ)+1)*u := (div_lt_iff₀ hu).mp (Nat.lt_floor_add_one (s/u))
  linarith [mul_le_mul_of_nonneg_right hk' hu.le]

theorem longer_mesh {w r t : ℝ} (h : MeshSize t r w m) (hk : 0 < k) :
    ∃ n, m ≤ n ∧ MeshSize (k*t) r w n := by
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.mul_pos hk (Nat.succ_pos m)).ne'
  change k * (m+1) = n+1 at hn
  have ha := Nat.le_mul_of_pos_left (m+1) hk
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  refine ⟨n,by omega, h.time.trans (le_mul_of_one_le_left (by linarith [h.time]) hk'),
    h.pos,h.small,h.lower,h.upper,?_⟩
  rw [← hn,Nat.cast_mul,mul_assoc,← h.length,beta,beta,mul_div_assoc]

end Mott

