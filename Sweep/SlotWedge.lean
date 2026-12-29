module

public import Sweep.SlotBranch

/-! # Bounds uniform in the physical length cutoff at fixed temperature -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Profile
set_option synthInstance.maxSize 512


open BoxGrid Chime Atlas Schedule Marked

set_option exponentiation.threshold 200000
set_option maxHeartbeats 1600000 in
theorem short_wedge :
    ∃ s δ : ℝ, 2048 ≤ s ∧ 0 < δ ∧
      ∀ x ≥ s, ∀ r : ℝ, 0 < r → r ≤ δ →
        ∀ v G : ℝ, 1 ≤ v → 10^19 ≤ G → r = G⁻¹ → beta x r = v*G →
        ∃ b : ℕ, ∀ᶠ L : ℕ in atTop, ∀ H₀ : ℕ, 1 ≤ H₀ → 16*H₀^2+3 ≤ L →
          (Nat.log 2 L)^b ≤ H₀ → ∀ ρ : ℝ, 0 ≤ ρ → ρ * (Nat.log 2 L:ℝ)^b * H₀ ≤ 1/2 →
          ∀ i, (Sweep.I v G i L - Sweep.macroI v G ρ i L) / L * H₀ ≤ (Nat.log 2 L:ℝ)^b := by
  obtain ⟨b,g,σ,hb⟩ := radix_exists
  obtain ⟨t,K,v,z,H,R,B,h,hk⟩ := (open_sizing hb).exists
  let s := (z:ℝ)^100000
  have hs : 2048 ≤ s := (show (2048:ℝ) ≤ z by linarith only [h.large]).trans
    (le_self_pow₀ h.one (by decide))
  obtain ⟨M,hr,hs₁,hs₂⟩ := h.dyadic_rows (s := s) le_rfl (pow_le_pow_right₀ h.one (by decide))
  obtain ⟨δ,hδ,h₀⟩ := timing_dyadic hs (8194*t) ((3*H)^3)
    (16+12*(3*H)^3) ((M+1)*R) hs₁ hs₂
  refine ⟨s,min δ (min 1 (Mott.strength/Real.exp (1/10))),hs,
    lt_min hδ (lt_min one_pos (div_pos Mott.strength_pos (Real.exp_pos _))),?_⟩
  have hf := h.base hr
  intro x ht r hp he v₀ G hv hG hρ hy₀
  obtain ⟨hr₁,hr₂⟩ := le_min_iff.mp (le_min_iff.mp he).2
  have hb₀ : Short.boosted r ≤ Mott.strength := by
    rw [Short.boosted,mul_comm]; exact (le_div_iff₀ (Real.exp_pos _)).mp hr₂
  obtain ⟨k,hi,y,hy,rfl⟩ := split_period (by linarith only [hs] : 0 < s) ht
  obtain ⟨κ,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  obtain ⟨q,d,l₀,w,hw,T⟩ := h₀ y hy r hp (le_min_iff.mp he).1
  obtain ⟨m,E,hm⟩ := block_mesh T.mesh hi
  obtain ⟨N,hn⟩ := Nat.exists_eq_succ_of_ne_zero
    (Nat.mul_pos h.rate (show 0 < q by omega)).ne'
  have hj : (M+1)*(N+1) = (M+1)*R*q := by rw [Nat.mul_assoc,hn]
  exact short_branch T E hm (h.outlook hr hw) (h.both_cost hr) (h.double_rows hr)
    (h.doubled hr hk) hj (h.sheet hr hn.symm) hf hr₁ hb₀ hv hG hρ hy₀

end Mott.Profile
