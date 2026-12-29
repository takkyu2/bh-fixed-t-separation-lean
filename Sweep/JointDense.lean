module

public import Sweep.JointPrize
public import Mott.Growth

/-! # A dense box at a prescribed, volume-independent accuracy -/

@[expose] public section
noncomputable section
open Classical Equiv Finset Filter
namespace Mott.Wind
open BoxGrid Atlas
set_option synthInstance.maxSize 512
set_option exponentiation.threshold 4096

variable {H L N M C S K g u z : ℕ}
  {ε D c r x τ b ζ : ℝ} {ℓ : Layout H}

theorem joint_fees (h : Climb ℓ g u z L) (e : ClimbExtra ℓ N M z D ε r)
    (R : Markers H M (2*coverCost ℓ.b) ζ) (hk : R.K ≤ z) (ht : 1024*ε ≤ ζ) :
    fees ℓ (212*u) (204*u) R.K M (2*coverCost ℓ.b) R.x R.τ (D*(L:ℝ)^2) ε
      (1/(z:ℝ)^24) (1/(z:ℝ)^10) (1/(z:ℝ)^60) + 12*ε ≤ ζ/2 := by
  have h₁ := small_reserve h e (by decide : 1 ≤ 2000)
  have h₂ := small_reserve h e (by decide : 1 ≤ 24)
  have h₃ := small_reserve h e (by decide : 1 ≤ 60)
  have h₄ := small_reserve h e (by decide : 1 ≤ 210)
  have h₅ := small_reserve h e (by decide : 1 ≤ 1)
  have h₆ := (small_product h.one le_rfl (by decide : 8+1 ≤ 10))
  have h₇ := (small_product h.one
    (show (R.K:ℝ)*(z:ℝ)^8 ≤ (z:ℝ)^9 by
      rw [pow_succ' (z:ℝ) 8]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) (by positivity))
    (by decide : 9+1 ≤ 10))
  have he : ε ≤ 1 := e.tiny.trans (by norm_num)
  have h₈ := pow_le_of_le_one e.grant.le he (by decide : 4 ≠ 0)
  have h₉ := pow_le_of_le_one e.grant.le he (by decide : 15 ≠ 0)
  have hx := h.reserve_bound
  rw [h.cap,Nat.cast_pow] at hx
  unfold fees shortCost omitFraction Layout.risk
  rw [h.grid,h.cap,Nat.cast_pow,Nat.cast_pow,pow_zero,pow_one]
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h.price_le e,hx,
    R.fee,ht,e.grant]

variable {J : ℕ} {dt v : ℝ} [NeZero L] {P : MeshLaw (L^3) J (cubicRates L r) v dt}

set_option maxHeartbeats 800000 in
theorem joint_dense (h : Climb ℓ g u z L) (e : ClimbExtra ℓ 0 M z D ε r)
    (R : Markers H M (2*coverCost ℓ.b) ζ) (hk : R.K ≤ z) (ht : 1024*ε ≤ ζ) (hz : ζ < 1)
    (hd : 2/R.b ≤ z) (hx : 2/R.x ≤ z)
    {κ : ℕ} (hκ : κ+1 ≤ z) (hw : 2048*ℓ.B ≤ H) (he : ThinRim ℓ ε)
    (B : StripPanel ℓ N M C S ε (D*(L:ℝ)^2) P.law)
    (B' : StackPanel ℓ κ N M C S ε (D*(L:ℝ)^2) P.law) (hL : 3 ≤ L) (hu : dt ≤ 1/(z:ℝ)^1024) :
    ∃ a : Fin (L^3), R.b/R.K ≤ P.law.eval (oneBox ζ (ℓ.area L (212*u)) a) := by
  have hp := h.realpos
  have U := h.dense_cuts e
  obtain ⟨t₁,ht₁,hv₁,hw₁,he₁⟩ := threshold P.law P.total Prod.snd U.number U.fits₁
  obtain ⟨t₂,ht₂,hv₂,hw₂,he₂⟩ := threshold P.law P.total Prod.snd U.number U.fits₂
  obtain ⟨he'⟩ := h.funding.compare (h.insert e) P.positive hu P.span ht₁ ht₂
    (le_trans (by exact_mod_cast hw₁) (mul_le_mul_of_nonneg_left U.first (Nat.cast_nonneg _)))
    (le_trans (by exact_mod_cast hw₂) (mul_le_mul_of_nonneg_left U.second (Nat.cast_nonneg _)))
    (le_trans (mul_le_mul_of_nonneg_left U.lower (Nat.cast_nonneg _)) (by exact_mod_cast hv₂))
    (by positivity) h.normalized_error
  have hb := at_cut h hk ht₁ hv₁
  have hl : 0 < ζ := lt_of_lt_of_le (mul_pos (by norm_num) e.grant) ht
  have hy : R.x * ((L^3:ℕ):ℝ) ≥ 2 := by
    rw [mul_comm]
    exact (div_le_iff₀ R.pos).mp (hx.trans (h.ratio.trans (by
      rw [Nat.cast_pow]
      exact le_self_pow₀ h.origin (by decide))))
  have hh : 2*(1/(z:ℝ)^30) ≤ R.b := by
    have hh := (div_le_comm₀ R.amount hp).mp hd
    rw [← mul_div_assoc,mul_one]
    exact (div_le_div_of_nonneg_left zero_le_two hp (le_self_pow₀ h.one (by decide))).trans hh
  obtain ⟨h₁,h₂⟩ := h.pay_copies hκ (U.paid ht₁ hv₁)
  exact joint_prize B B' he hL U.positive.le U.covers (h.joint_quality e hw hκ) (ordinary_cuts P he')
    (by positivity) h.variation (U.tight he₁) (U.tight he₂) h₁ h₂
    R.short hy hb.1 hb.2 R.count R.threshold.le hl hz R.valid hh (joint_fees h e R hk ht)

end Mott.Wind

