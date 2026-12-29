module

public import Sweep.UniformTail

/-! # A logarithmic upper bound on the number of absorbing tiles -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott
set_option synthInstance.maxSize 512

variable {E U Ω : Type} {n m k L : ℕ}


open Filter
open BoxGrid
namespace Atlas

variable {b g u z H N M : ℕ} {σ : ℝ} {ℓ : Layout H}
variable {q D ε r : ℝ}
variable {R C S d k₀ j V Q : ℕ} {θ : ℝ}

set_option exponentiation.threshold 4096

def capPrice (b : ℕ) := 12*b^210

theorem logarithmic_level (hb : 1 < b) (v : ℕ) :
    ∀ᶠ L : ℕ in atTop, ∃ u, v ≤ u ∧ 2^((b^u)^208) ≤ L ∧ L^12 ≤ 2^((b^u)^210) ∧
      (b^u)^210 ≤ capPrice b * (Nat.log 2 L + 1) := by
  let f := fun k : ℕ => 2^((b^k)^210)
  have hf (k : ℕ) : k ≤ f k := calc
    _ ≤ b^k := (below_binary k).trans (Nat.pow_le_pow_left hb k)
    _ ≤ (b^k)^210 := by simpa using
      Nat.pow_le_pow_right (pow_pos (Nat.zero_lt_of_lt hb) k) (show 1 ≤ 210 by decide)
    _ ≤ _ := below_binary _
  let h := max v (12*b^208)
  filter_upwards [eventually_ge_atTop (f h)] with L hL
  have hL' : f h ≤ L^12 := le_trans (by
    have hs : 0 < f h := by unfold f; positivity
    simpa using Nat.pow_le_pow_right hs (show 1 ≤ 12 by decide)) (Nat.pow_le_pow_left hL 12)
  obtain ⟨u,hu,h₁,h₂⟩ := bracket f hf hL'
  have hm : 12*b^208 ≤ b^u := (le_max_right _ _).trans
    (hu.trans ((below_binary _).trans (Nat.pow_le_pow_left hb _)))
  refine ⟨u+1,by have := (le_max_left _ _).trans hu; omega,?_,h₂.le,?_⟩
  · apply le_of_not_gt
    intro hx
    have hle : (2^((b^(u+1))^208))^12 ≤ f u := by
      unfold f
      rw [← pow_mul,pow_succ b,mul_pow,mul_assoc]
      refine Nat.pow_le_pow_right (by decide) ?_
      rw [show (b^u)^210 = (b^u)^208*(b^u)^2 from pow_add _ 208 2,mul_comm (b^208)]
      have hp : 0 < b := Nat.zero_lt_of_lt hb
      exact Nat.mul_le_mul_left _ (hm.trans
        (by simpa using Nat.pow_le_pow_right (pow_pos hp u) (show 1 ≤ 2 by decide)))
    exact (Nat.pow_lt_pow_left hx (by decide : 12 ≠ 0)).not_ge (hle.trans h₁)
  have hx := Nat.pow_lt_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) L)
    (by decide : 12 ≠ 0)
  rw [← pow_mul] at hx
  have hz := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (h₁.trans_lt hx)
  rw [capPrice,pow_succ b,mul_pow]
  refine (Nat.mul_le_mul_right (b^210) hz.le).trans_eq ?_
  rw [Nat.succ_eq_add_one]
  ring

namespace Base
variable (h : Base ℓ g M C S ε)
include h

theorem log_growing (N : ℕ) (hd : 0 < D) (hr : 0 < r) (hr' : r ≤ 1) :
    ∀ᶠ L : ℕ in atTop, ∃ u z d, ∃ he : (210*g)*u ≤ d,
      Climb (ℓ.resize he) g u z L ∧ ClimbExtra ℓ N M z D ε r ∧
        (ℓ.resize he).capacity ≤ capPrice ℓ.b * (Nat.log 2 L + 1) := by
  have hb := h.radix.base
  have hi := pow_unbounded hb
  have hj := pow_unbounded (show 1 < 2 by decide)
  have ht : ∀ᶠ u : ℕ in atTop, 1 ≤ u ∧ 10000+1000*g ≤ ℓ.b^u ∧
      2000*g ≤ 2^u ∧ 40000*H ≤ ℓ.b^u ∧ 2*H^3 ≤ 2^u ∧
      coverCost ℓ.b ≤ (↑(ℓ.b^u:ℕ):ℝ) ∧ ClimbExtra ℓ N M (ℓ.b^u) D ε r :=
    (eventually_ge_atTop 1).and ((hi.eventually (eventually_ge_atTop _)).and
      ((hj.eventually (eventually_ge_atTop _)).and ((hi.eventually (eventually_ge_atTop _)).and
        ((hj.eventually (eventually_ge_atTop _)).and
          (((cast_unbounded hb).eventually (eventually_ge_atTop _)).and (h.extra N hd hr hr'))))))
  obtain ⟨v,hv⟩ := eventually_atTop.mp ht
  filter_upwards [logarithmic_level hb v] with L hL
  obtain ⟨u,hu,hl,hh,hcap⟩ := hL
  obtain ⟨hp,hf,hm,hw,hs,hc,he⟩ := hv u hu
  have hs' : 6*H*ℓ.b^((210*g)*u) ≤ L := calc
    _ ≤ ℓ.b^u*ℓ.b^((210*g)*u) := Nat.mul_le_mul_right _ (by omega)
    _ = (ℓ.b^u)^(210*g+1) := by rw [Nat.mul_comm (210*g),pow_mul,pow_succ']
    _ ≤ 2^((ℓ.b^u)^208) :=
      poly_at_height (pow_pos ℓ.base_pos _) (by omega) (by decide)
    _ ≤ L := hl
  obtain ⟨d,h₁,h₂,h₃⟩ := choose_depth hb ℓ.width hs'
  have hcl : Climb (ℓ.resize h₁) g u (ℓ.b^u) L :=
    ⟨h.radix,hp,rfl,rfl,hl,hh,hf,hm,hw,hs,h.pad,h₂,h₃,hc⟩
  exact ⟨u,_,d,h₁,hcl,he,hcl.cap.le.trans hcap⟩

end Base
end Atlas
end Mott

