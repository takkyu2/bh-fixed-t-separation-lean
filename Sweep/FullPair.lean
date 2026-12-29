module

public import Sweep.StackGain
public import Mott.Growth

/-! # The two-label probability on the entire strong-coupling wedge -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott.Marked
set_option synthInstance.maxSize 512


open BoxGrid Chime Atlas Schedule

set_option exponentiation.threshold 200000

theorem block_mesh {m k : ℕ} {w r t : ℝ} (h : MeshSize t r w m) (hk : 0 < k+1) :
    ∃ n, Weeks k m n ∧ MeshSize (↑(k+1:ℕ)*t) r w n := by
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.mul_pos hk (Nat.succ_pos m)).ne'
  change (k+1) * (m+1) = n+1 at hn
  have hk' : (1:ℝ) ≤ ↑(k+1:ℕ) := by exact_mod_cast hk
  refine ⟨n,⟨hn.symm⟩, h.time.trans (le_mul_of_one_le_left (by linarith [h.time]) hk'),
    h.pos,h.small,h.lower,h.upper,?_⟩
  rw [← hn,Nat.cast_mul,mul_assoc,← h.length,beta,beta,mul_div_assoc]

theorem weaken_extra {H κ M Z : ℕ} {ℓ : Layout H} {D ε r : ℝ}
    (hx : ClimbExtra ℓ κ M Z D ε r) : ClimbExtra ℓ 0 M Z D ε r :=
  { hx with rows := by have := hx.rows; omega }

set_option maxHeartbeats 3200000 in
theorem full_pair :
    ∃ s δ p : ℝ, 2048 ≤ s ∧ 0 < δ ∧ 0 < p ∧
      ∀ x ≥ s, ∀ r : ℝ, 0 < r → r ≤ δ →
        ∀ᶠ L : ℕ in atTop, p ≤ P₂ L r (beta x r) + 1 / ((L^3:ℕ):ℝ) := by
  obtain ⟨b,g,σ,hb⟩ := radix_exists
  obtain ⟨t,K,v,z,H,R,B,h,hk⟩ := (open_sizing hb).exists
  let s := (z:ℝ)^100000
  have hs : 2048 ≤ s := (show (2048:ℝ) ≤ z by linarith only [h.large]).trans
    (le_self_pow₀ h.one (by decide))
  obtain ⟨M,hr,hs₁,hs₂⟩ := h.dyadic_rows (s := s) le_rfl (pow_le_pow_right₀ h.one (by decide))
  obtain ⟨δ,hδ,h₀⟩ := timing_dyadic hs (8194*t) ((3*H)^3)
    (16+12*(3*H)^3) ((M+1)*R) hs₁ hs₂
  have hshare := Atlas.share_pos h.height_pos M (coverCost_pos (zero_lt_one.trans hb.base))
  refine ⟨s,min δ 1,(Atlas.share H M (coverCost b))^2,hs,lt_min hδ one_pos,
    pow_pos hshare _,?_⟩
  have hd := mul_pos zero_lt_two Catalogue.comparison_pos
  have hf := h.base hr
  intro x ht r hp he
  obtain ⟨k,hi,y,hy,rfl⟩ := split_period (by linarith only [hs] : 0 < s) ht
  obtain ⟨κ,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  obtain ⟨q,d,l₀,w,hw,T⟩ := h₀ y hy r hp (le_min_iff.mp he).1
  obtain ⟨m,E,hm⟩ := block_mesh T.mesh hi
  obtain ⟨N,hn⟩ := Nat.exists_eq_succ_of_ne_zero
    (Nat.mul_pos h.rate (show 0 < q by omega)).ne'
  have hj : (M+1)*(N+1) = (M+1)*R*q := by rw [Nat.mul_assoc,hn]
  filter_upwards [hf.growing κ hd hp (le_min_iff.mp he).2,
    eventually_ge_atTop 3,eventually_ge_atTop (3*H)] with L hbox hL hH
  obtain ⟨u,Z,d',hh,hc,hx⟩ := hbox
  let : NeZero (3*H) := ⟨(Nat.mul_pos (by decide) h.height_pos).ne'⟩
  let : NeZero L := ⟨(lt_of_lt_of_le (by decide : 0 < 3) hL).ne'⟩
  have hf' := stack_lower (ℓ := h.layout.resize hh) (z := Z) T E hm hL ⟨h.height_pos,hH⟩ (zone_of_size rfl hc.short)
    (outlook_resize (h.outlook hr hw) hh) (h.both_cost hr) (h.double_rows hr)
    h.wide_tile (h.doubled hr hk) hj ((h.sheet hr hn.symm).resize hh) (hf.costs hh hc hx)
    hx.rows hc ((weaken_extra hx).resize hh)
  exact hf'

end Mott.Marked

