module

public import Sweep.ProductTags
public import Sweep.TwinSum

/-! # A deterministic transfer of single and double cutoff errors -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott.Tags
set_option synthInstance.maxSize 512

open Patch Catalogue
variable {R L k n m d K : ℕ} {r t h w β ε : ℝ}
  {x y : Site L}


variable [NeZero K]
theorem below_tag (hr : 0 ≤ r) (ht : 0 ≤ t) (d k : ℕ) (Z : Finset (Film (Site L) K n m)) :
    let u := allowance (k+1) r (elapsed n m t)
    let a := tagged (k+1) (cubicRates L r) t Z
    let b := u * sampled d k r t Z
    0 ≤ b ∧ b ≤ a ∧ a ≤ ((L^3:ℕ):ℝ) * u ∧
      a - b ≤ ((L^3:ℕ):ℝ) * (Real.exp (-(d:ℝ)) * u) := by
  intro u a b
  have ha : a = ∑ x, rootedWeight x k r t Z := cut_split _
  have hb : b = ∑ x, u * sample x d k r t Z := mul_sum _ _ _
  have hh (x : Site L) : 0 ≤ u * sample x d k r t Z ∧
      u * sample x d k r t Z ≤ rootedWeight x k r t Z ∧
      rootedWeight x k r t Z ≤ u ∧
      rootedWeight x k r t Z - u * sample x d k r t Z ≤ Real.exp (-(d:ℝ)) * u := by
    have hp : 0 < u := allowance_pos _ _ _
    obtain ⟨ha,hb,hc,he⟩ := (film_paid hr ht x d (k+1) (loads Z)).diagonal
    have hh := free_cost hr ht x k n m
    unfold sample rootedWeight
    rw [mul_div_cancel₀ _ hp.ne']
    exact ⟨ha,hb,hc.trans hh,he.trans (mul_le_mul_of_nonneg_left hh (Real.exp_pos _).le)⟩
  rw [ha,hb,← sum_sub_distrib]
  exact ⟨sum_nonneg fun x _ => (hh x).1,sum_le_sum fun x _ => (hh x).2.1,
    (sum_le_sum fun x _ => (hh x).2.2.1).trans_eq (by rw [sum_const,card_univ,site_card,nsmul_eq_mul]),
    (sum_le_sum fun x _ => (hh x).2.2.2).trans_eq (by rw [sum_const,card_univ,site_card,nsmul_eq_mul])⟩

theorem drop_square (hr : 0 ≤ r) (ht : 0 ≤ t) (d k : ℕ) (Z : Finset (Film (Site L) K n m)) :
    let u := allowance (k+1) r (elapsed n m t)
    |(tagged (k+1) (cubicRates L r) t Z)^2 - u^2 * (sampled d k r t Z)^2| ≤
      2 * Real.exp (-(d:ℝ)) * u^2 * ((L^3:ℕ):ℝ)^2 := by
  intro u
  obtain ⟨ha,hb,hc,he⟩ := below_tag hr ht d k Z
  rw [← mul_pow,abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ ha hb _)),sq_sub_sq]
  have hu := add_le_add hc (hb.trans hc)
  exact (mul_le_mul hu he (sub_nonneg.mpr hb)
    ((add_nonneg (ha.trans hb) ha).trans hu)).trans_eq (by unfold u; ring)

end Mott.Tags

