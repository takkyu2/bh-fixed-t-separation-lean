module

public import Sweep.TicketBranch

/-! # A split-merge inequality at every fixed point of the full strong-coupling wedge -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Marked
set_option synthInstance.maxSize 512


open BoxGrid Chime Atlas Schedule

set_option exponentiation.threshold 200000
set_option maxHeartbeats 1600000 in
theorem all_budgets :
    ∃ s δ c : ℝ, 2048 ≤ s ∧ 0 < δ ∧ 0 < c ∧
      ∀ x ≥ s, ∀ r : ℝ, 0 < r → r ≤ δ →
        ∀ η : ℝ, 0 < η → ∀ Z : ℝ, 1 ≤ Z → ∀ C₀ : ℕ, 0 < C₀ →
        ∀ b₀ : ℝ, 0 ≤ b₀ → ∀ k₀ : ℕ,
        ∀ᶠ L : ℕ in atTop, thermal_bound L C₀ k₀ r (beta x r) c b₀ η Z := by
  obtain ⟨b,g,σ,hb⟩ := radix_exists
  obtain ⟨t,K,v,z,H,R,B,h,hk⟩ := (open_sizing hb).exists
  let s := (z:ℝ)^100000
  have hs : 2048 ≤ s := (show (2048:ℝ) ≤ z by linarith only [h.large]).trans
    (le_self_pow₀ h.one (by decide))
  obtain ⟨M,hr,hs₁,hs₂⟩ := h.dyadic_rows (s := s) le_rfl (pow_le_pow_right₀ h.one (by decide))
  obtain ⟨δ,hδ,h₀⟩ := timing_dyadic hs (8194*t) ((3*H)^3)
    (16+12*(3*H)^3) ((M+1)*R) hs₁ hs₂
  refine ⟨s,min δ 1,coverCost b,hs,lt_min hδ one_pos,coverCost_pos ((show 0 < 1024 by decide).trans_le hb.wide),?_⟩
  have hf := h.base hr
  intro x ht r hp he η hη Z' hZ' C₀ hC b₀ hb₀ k₀
  obtain ⟨k,hi,y,hy,rfl⟩ := split_period (by linarith only [hs] : 0 < s) ht
  obtain ⟨κ,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  obtain ⟨q,d,l₀,w,hw,T⟩ := h₀ y hy r hp (le_min_iff.mp he).1
  obtain ⟨m,E,hm⟩ := block_mesh T.mesh hi
  obtain ⟨N,hn⟩ := Nat.exists_eq_succ_of_ne_zero
    (Nat.mul_pos h.rate (show 0 < q by omega)).ne'
  have hj : (M+1)*(N+1) = (M+1)*R*q := by rw [Nat.mul_assoc,hn]
  exact budget_branch T E hm (h.outlook hr hw) (h.both_cost hr) (h.double_rows hr)
    (h.doubled hr hk) hj (h.sheet hr hn.symm) hf (le_min_iff.mp he).2 hη hZ' hC hb₀ k₀

end Mott.Marked
