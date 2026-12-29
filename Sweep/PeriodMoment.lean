module

public import Sweep.PeriodCount

/-! # Uniform moment bounds from tails of integer-valued observables -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Weighted
set_option synthInstance.maxSize 512


variable {Ω : Type} (P : Weighted Ω) {j M k p : ℕ} {b : ℝ}


def tailCap (M k : ℕ) (b : ℝ) :=
  (M:ℝ)^k + 2^k*b*(∑' t : ℕ, 1/(t:ℝ)^2)

theorem layer_price (hk : k+2 ≤ p) (h : 1 ≤ j) (hb : 0 ≤ b) :
    ((j+1:ℕ):ℝ)^k * (b/(j:ℝ)^p) ≤ 2^k*b*(1/(j:ℝ)^2) := by
  have hh : (1:ℝ) ≤ j := Nat.one_le_cast.mpr h
  have hj : (0:ℝ) < j := zero_lt_one.trans_le hh
  have h₁ : ((j+1:ℕ):ℝ) ≤ 2*j := by push_cast; linarith
  refine (mul_le_mul (pow_le_pow_left₀ (by positivity) h₁ k)
    (div_le_div_of_nonneg_left hb (by positivity) (pow_le_pow_right₀ hh hk))
    (by positivity) (by positivity)).trans_eq ?_
  rw [mul_pow,pow_add]
  field_simp

theorem layers (ht : P.total = 1) (f : Ω → ℕ)
    (hM : 1 ≤ M) (hk : k+2 ≤ p) (hb : 0 ≤ b)
    (h : ∀ j ≥ M, P.event (fun x => j < f x) ≤ b/(j:ℝ)^p) :
    P.eval (fun x => (f x:ℝ)^k) ≤ tailCap M k b := by
  let D := Icc M (P.dom.sup f)
  let g (t : ℕ) (x : Ω) := ((t+1:ℕ):ℝ)^k * flag (t < f x)
  have hn (t x) : 0 ≤ g t x := mul_nonneg (by positivity) (flag_nonneg _)
  refine le_trans (b := P.eval fun x => (M:ℝ)^k + ∑ t ∈ D, g t x) (P.eval_mono ?_) ?_
  · intro x hx
    rcases le_or_gt (f x) M with he|he
    · exact (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr he) _).trans
        (le_add_of_nonneg_right (sum_nonneg fun t _ => hn t x))
    have hd : f x - 1 ∈ D := mem_Icc.mpr ⟨by omega,
      (Nat.sub_le _ _).trans (Finset.le_sup hx)⟩
    refine le_add_of_nonneg_of_le (by positivity) (le_trans ?_
      (single_le_sum (fun t _ => hn t x) hd))
    unfold g
    rw [flag_one (show f x-1 < f x by omega),Nat.sub_add_cancel (by omega : 1 ≤ f x),mul_one]
  rw [P.eval_add,P.const_eval ht,P.eval_sum,tailCap]
  refine add_le_add le_rfl (le_trans (b := 2^k*b*∑ t ∈ D, 1/(t:ℝ)^2) ?_ ?_)
  · rw [mul_sum]
    refine sum_le_sum fun t ht' => ?_
    have ht₀ := (mem_Icc.mp ht').1
    unfold g
    rw [P.eval_mul,← P.event_flag]
    exact (mul_le_mul_of_nonneg_left (h t ht₀) (by positivity)).trans
      (layer_price hk (hM.trans ht₀) hb)
  exact mul_le_mul_of_nonneg_left (Summable.sum_le_tsum D (fun _ _ => by positivity)
    (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))) (by positivity)

end Mott.Weighted
