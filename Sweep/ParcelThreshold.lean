module

public import Sweep.ParcelChoose

/-! # All scale constants are chosen before taking the integer box limit -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Profile
set_option synthInstance.maxSize 512

open BoxGrid Atlas Atlas.Stack Filter
set_option exponentiation.threshold 4096
variable {g v u x z H L N M m C k a d : ℕ} {ℓ : Layout H} {D ε r μ δ ν : ℝ}


theorem prepared_tail (ℓ : Layout H) (g m M C a : ℕ)
    (hμ : 0 < μ) (hμ' : μ ≤ 1) (hν : 0 < ν) (hε : 0 < ε) :
    ∀ᶠ x : ℕ in atTop, Prepared ℓ g x m M C a μ ν ε := by
  have hn := tendsto_natCast_atTop_atTop (R := ℝ)
  have hh : Tendsto (fun x : ℕ => 1/(x:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hn
  have hp : 0 < μ^2 := by positivity
  filter_upwards [eventually_ge_atTop (minSize g),eventually_ge_atTop H,
    eventually_ge_atTop m,eventually_ge_atTop (M+1),eventually_ge_atTop C,
    eventually_ge_atTop a,hh.eventually (ge_mem_nhds hμ),hh.eventually (ge_mem_nhds hν),
    hh.eventually (ge_mem_nhds (pow_pos hε 15)),hn.eventually (eventually_ge_atTop (ℓ.cost*2/μ^2)),
    hn.eventually (eventually_ge_atTop (Stack.budget ℓ m M μ / μ^2))] with
    x h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁
  exact ⟨h₁,h₂,h₃,h₄,h₅,h₆,hμ,hμ',h₇,h₈,h₉,(div_le_iff₀ hp).mp h₁₀,(div_le_iff₀ hp).mp h₁₁⟩

theorem locate (h : Climb ℓ g u z L) {W : ℕ} (hz : ℓ.b^(expn g * (W+1)) ≤ z) :
    ∃ v x, TwinScale g u v ∧ x = ℓ.b^v ∧ W ≤ x := by
  rw [h.level] at hz
  have hb : 1 < ℓ.b := by have := h.radix.wide; omega
  have hu : expn g*(W+1) ≤ u := (pow_le_pow_iff_right₀ hb).mp hz
  have hs : expn g ≤ u := (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans hu
  have he : 0 < expn g := by have := h.radix.size; unfold expn raise; positivity
  have hv : W+1 ≤ u/expn g :=
    (Nat.le_div_iff_mul_le he).mpr ((Nat.mul_comm _ _).le.trans hu)
  refine ⟨_,_,twin_div h.radix.size hs,rfl,?_⟩
  exact (Nat.le_succ _).trans (hv.trans ((below_binary _).trans (Nat.pow_le_pow_left hb _)))

theorem threshold (ℓ : Layout H) (g κ M C a : ℕ) (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ Z : ℕ, ∀ {u z L d N : ℕ} {D r : ℝ} {hd : 210*g*u ≤ d},
      Climb (ℓ.resize hd) g u z L → ClimbExtra (ℓ.resize hd) N M z D ε r → Z ≤ z →
      κ+1 ≤ z ∧ a ≤ z ∧ 1/(z:ℝ) ≤ δ ∧
      ∃ G : Route (ℓ.resize hd) (204*u) (κ+1) M C (L^2) ε, Affordable G a (D*(L:ℝ)^2) δ δ := by
  let K := coefficient (κ+1) M C
  have hp : 0 < 2*K := mul_pos zero_lt_two (coefficient_pos _ _ _)
  let μ := min (δ/(2*K)) 1
  have hm : 0 < μ := lt_min (div_pos hδ hp) zero_lt_one
  obtain ⟨W,hW⟩ := eventually_atTop.1 (prepared_tail ℓ g (κ+1) M C a hm (min_le_right _ _) hδ hε)
  refine ⟨ℓ.b^(expn g * (W+1)),?_⟩
  intro u z L d N D r hd h f hz
  obtain ⟨v,x,s,hx,hw⟩ := locate h (W := W) hz
  have he := hW x hw
  have ho := he.move hd (s.level h hx)
  refine ⟨ho.tags,ho.length,ho.all,route_exists h f s hx (he.move hd le_rfl) ?_⟩
  rw [← mul_assoc,mul_comm]
  exact (le_div_iff₀ hp).mp (min_le_left _ _)

end Mott.Profile
