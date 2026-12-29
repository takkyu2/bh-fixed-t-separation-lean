module

public import Sweep.CoreAllowance

/-! # An arbitrarily small missing fraction at a volume over logarithm cutoff -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott.Marked
set_option synthInstance.maxSize 512


open BoxGrid Chime Atlas Schedule

set_option exponentiation.threshold 200000

def PreciseTail (η s δ : ℝ) (A : ℕ) :=
  ∀ᶠ L : ℕ in atTop, ∀ x ≥ s, ∀ r : ℝ, 0 < r → r ≤ δ →
    ∀ k : ℕ, 0 < k → k*(A * (Nat.log 2 L + 1)) ≤ L^3 → 1-η ≤ tail L r (beta x r) k

set_option maxHeartbeats 2500000 in
theorem precise_tail {η : ℝ} (hη : 0 < η) :
    ∃ (s δ : ℝ) (A : ℕ), 2048 ≤ s ∧ 0 < δ ∧ 0 < A ∧ PreciseTail η s δ A := by
  obtain ⟨b,g,σ,hb⟩ := radix_exists
  obtain ⟨t,⟨K,v,z,H,R,B,h,hk⟩,ht⟩ := ((open_sizing hb).and
    (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (14/η)))).exists
  have hz := h.realpos
  have hle : 1-η ≤ 1-14*(1/(z:ℝ)) := by
    have ht' : (t:ℝ) ≤ z := by exact_mod_cast (show t ≤ z by rw [h.power]; exact below_binary _)
    have h' := (div_le_iff₀ hη).mp (ht.trans ht')
    rw [← mul_div_assoc,mul_one]
    exact sub_le_sub_left ((div_le_iff₀ hz).mpr (by rwa [mul_comm])) _
  have hb' : (B:ℝ) ≤ 1/(z:ℝ)*H := by
    rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ hz]
    suffices B*z ≤ H by exact_mod_cast this
    refine (Nat.mul_le_mul_right z (show B ≤ z by have := h.small_drift; omega)).trans ?_
    rw [h.side,← sq]
    exact Nat.pow_le_pow_right h.pos (by have := h.high; omega)
  let s := (z:ℝ)^100000
  have hs : 2048 ≤ s := (show (2048:ℝ) ≤ z by linarith only [h.large]).trans
    (le_self_pow₀ h.one (by decide))
  obtain ⟨M,hr,hs₁,hs₂⟩ := h.dyadic_rows (s := s) le_rfl (pow_le_pow_right₀ h.one (by decide))
  obtain ⟨δ,hδ,h₀⟩ := timing_dyadic hs (8194*t) ((3*H)^3)
    (16+12*(3*H)^3) ((M+1)*R) hs₁ hs₂
  refine ⟨s,δ,z*logFee H M b,hs,hδ,
    Nat.mul_pos h.pos (logFee_pos h.height_pos M (Nat.zero_lt_of_lt hb.base)),?_⟩
  have hd := mul_pos zero_lt_two Catalogue.comparison_pos
  have hf := h.base hr
  unfold PreciseTail
  filter_upwards [hf.log_growing 0 hd one_pos le_rfl,
    eventually_ge_atTop 3,eventually_ge_atTop (3*H)] with L hbox hL hH
  obtain ⟨u,Z,d',hh,hc,hx,hcap⟩ := hbox
  let : NeZero (3*H) := ⟨(Nat.mul_pos (by decide) h.height_pos).ne'⟩
  let : NeZero L := ⟨(lt_of_lt_of_le (by decide) hL).ne'⟩
  intro x ht r hp he a ha ha'
  obtain ⟨k,hi,y,hy,rfl⟩ := split_period (by linarith : 0 < s) ht
  obtain ⟨q,d,l₀,w,hw,T⟩ := h₀ y hy r hp he
  obtain ⟨m,hsub,hm⟩ := longer_mesh T.mesh hi
  obtain ⟨N,hn⟩ := Nat.exists_eq_succ_of_ne_zero
    (Nat.mul_pos h.rate (show 0 < q by omega)).ne'
  have hj : (M+1)*(N+1) = (M+1)*R*q := by rw [Nat.mul_assoc,hn]
  refine hle.trans ?_
  exact precise_lower (H := H) (M := M) (L := L) (ℓ := h.layout.resize hh) h.pos
    (by field_simp; norm_num) ha ha' hcap T hsub hm hL ⟨h.height_pos,hH⟩ (zone_of_size rfl hc.short)
    (outlook_resize (h.outlook hr hw) hh) (h.both_cost hr) (h.double_rows hr)
    hb' (h.doubled hr hk) hj ((h.sheet hr hn.symm).resize hh) (hf.costs hh hc hx)
    hc (hx.resize hh)

end Mott.Marked
