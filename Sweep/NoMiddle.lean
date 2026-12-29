module

public import Sweep.PriorTail

/-! # No positive expected mass at intermediate cycle lengths in the full wedge -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott.Marked
set_option synthInstance.maxSize 512



open BoxGrid Chime Atlas Schedule
set_option exponentiation.threshold 200000
set_option maxHeartbeats 3200000 in
theorem no_middle :
    ∃ s δ : ℝ, 2048 ≤ s ∧ 0 < δ ∧
      ∀ x ≥ s, ∀ r : ℝ, 0 < r → r ≤ δ →
        ∀ p : ℕ, 0 < p → ∀ η : ℝ, 0 < η → ∃ a : ℕ,
          ∀ᶠ L : ℕ in atTop, ∀ k : ℕ, 0 < k → k^p*L ≤ (L^3)^p →
            tail L r (beta x r) a - tail L r (beta x r) k ≤ η := by
  obtain ⟨b,g,σ,hb⟩ := radix_exists
  obtain ⟨t,K,v,z,H,R,B,h,hk⟩ := (open_sizing hb).exists
  let s := (z:ℝ)^100000
  have hs : 2048 ≤ s := (show (2048:ℝ) ≤ z by linarith only [h.large]).trans
    (le_self_pow₀ h.one (by decide))
  obtain ⟨M,hr,hs₁,hs₂⟩ := h.dyadic_rows (s := s) le_rfl (pow_le_pow_right₀ h.one (by decide))
  obtain ⟨δ,hδ,h₀⟩ := timing_dyadic hs (8194*t) ((3*H)^3)
    (16+12*(3*H)^3) ((M+1)*R) hs₁ hs₂
  refine ⟨s,min δ 1,hs,lt_min hδ one_pos,?_⟩
  have hd := mul_pos zero_lt_two Catalogue.comparison_pos
  have hf := h.base hr
  intro x ht r hp he p hpos η hη
  obtain ⟨k,hi,y,hy,rfl⟩ := split_period (by linarith only [hs] : 0 < s) ht
  obtain ⟨κ,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  obtain ⟨q,d,l₀,w,hw,T⟩ := h₀ y hy r hp (le_min_iff.mp he).1
  obtain ⟨m,E,hm⟩ := block_mesh T.mesh hi
  obtain ⟨N,hn⟩ := Nat.exists_eq_succ_of_ne_zero
    (Nat.mul_pos h.rate (show 0 < q by omega)).ne'
  have hj : (M+1)*(N+1) = (M+1)*R*q := by rw [Nat.mul_assoc,hn]
  obtain ⟨w₀,hw₀⟩ := exists_nat_gt (1/η)
  obtain ⟨L₀,u₀,Z₀,d₀,hh₀,hc₀,hx₀⟩ :=
    (hf.growing (κ+w₀) hd hp (le_min_iff.mp he).2).exists
  have hκ : κ+1 ≤ Z₀ := by have := hx₀.rows; omega
  have hsmall : 1/(Z₀:ℝ) ≤ η := by
    rw [div_le_iff₀ hc₀.realpos,mul_comm]
    exact (div_le_iff₀ hη).mp (hw₀.le.trans (Nat.cast_le.mpr (by have := hx₀.rows; omega)))
  refine ⟨Z₀^600,?_⟩
  filter_upwards [hf.growing (Z₀+p) hd hp (le_min_iff.mp he).2,
    eventually_ge_atTop 3,eventually_ge_atTop (3*H)] with L hbox hL hH
  obtain ⟨u,Z,d',hh,hc,hx⟩ := hbox
  let : NeZero (3*H) := ⟨(Nat.mul_pos (by decide) h.height_pos).ne'⟩
  let : NeZero L := ⟨(lt_of_lt_of_le (by decide : 0 < 3) hL).ne'⟩
  intro k hk' hk''
  have hz := hx.rows
  refine le_trans ?_ hsmall
  exact prior_tail T E hm hL ⟨h.height_pos,hH⟩ (zone_of_size rfl hc.short)
    (outlook_resize (h.outlook hr hw) hh) (h.both_cost hr) (h.double_rows hr)
    (h.doubled hr hk) hj ((h.sheet hr hn.symm).resize hh) (hf.costs hh hc hx)
    hc₀ ((weaken_extra hx₀).resize hh₀) hc ((weaken_extra hx).resize hh)
    (by omega) hκ hpos (by omega) hk' hk''

end Mott.Marked

