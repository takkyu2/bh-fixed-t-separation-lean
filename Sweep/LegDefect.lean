module

public import Sweep.LegProbe

/-! # Centered endpoint scores spend at most two extra units on disjoint operations -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott
set_option synthInstance.maxSize 512



variable {S : Type} [Fintype S] [DecidableEq S] {p J T : ℕ}
  {B : Matrix S S ℝ} {h t : ℝ}
variable [NeZero p] {ι : Type} [Fintype ι] {F : ι → Ticket S}
  {n a c : ℕ} {H δ r : ℝ} {D : Ticket S}


variable {A : S → S → ℝ} {x y : Fin p}

namespace Ticket

theorem sensor_missing (D : Ticket S) (B : Matrix S S ℝ) (h : ℝ) (ht : 0 ≤ t)
    {N : Wiring p → ℝ} (hN : ∀ σ, N σ ∈ Set.Icc (0:ℝ) 1)
    (hA : ∀ z w, |A z w| ≤ 1) (x y : Fin p)
    (z : Strip S p T) {w : ℝ} (hw : |w| ≤ 1) :
    |sensor A x y z.1 * (w * D.change N z.1) - (D.gate p T B h t).take z * w *
      (monitor A x y N (D.act z.1) - monitor A x y N z.1)| ≤
      1 * D.loss t z + (flag (D.Touch z.1.1 x) + flag (D.Touch z.1.1 y)) := by
  have hs := D.read_missing B h ht hN z hw
  have hh := D.sensor_move hA x y z.1
  have hk : |(D.gate p T B h t).take z * w| ≤ 1 := by
    rw [abs_mul,Device.take,abs_of_nonneg (flag_nonneg _)]
    exact (mul_le_of_le_one_right (flag_nonneg _) hw).trans (flag_unit _).2
  have he : ∀ a b c d e f g : ℝ, a * (b * (c-d)) - e*b*(f*(c-g)-a*(d-g)) =
      a*(b*(c-d)-e*b*(c-d)) - e*b*((f-a)*(c-g)) := by intros; ring
  rw [monitor,monitor,change,he]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (sensor_unit hA x y _)).trans hs
  rw [abs_mul]
  refine (mul_le_of_le_one_left (abs_nonneg _) hk).trans ?_
  rw [abs_mul]
  exact (mul_le_mul hh (centered hN _) (abs_nonneg _)
    ((abs_nonneg _).trans hh)).trans_eq (by ring)

end Ticket

omit [DecidableEq S] [Fintype S] [NeZero p] in
theorem sensor_slack (ht : 0 < t) (hr : 0 < r) (hc : 0 < c) (hs : c*t*r ≤ 1)
    (hH : Real.exp 6 / (c*t*r)^(2*a) ≤ H) (hd : 0 ≤ δ)
    (h₁ : Operations.cost H 1 0 ≤ δ^2 * Fintype.card ι) :
    2 ≤ (δ/2) * Fintype.card ι := by
  have ht' : 7 ≤ H := by
    refine le_trans (b := Real.exp 6) (by linarith only [Real.add_one_le_exp 6]) ?_
    exact (le_div_self (Real.exp_pos _).le (by positivity) (pow_le_one₀ (by positivity) hs)).trans hH
  simp only [Operations.cost,mul_one,Nat.cast_zero,mul_zero,add_zero] at h₁
  have hm : 16 ≤ δ^2 * Fintype.card ι :=
    le_trans (by nlinarith only [ht'] : 16 ≤ (H+1)^2) h₁
  have hn : 0 < Fintype.card ι := by
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz,Nat.cast_zero,mul_zero] at hm
    norm_num at hm
  have hq : (1:ℝ) ≤ Fintype.card ι := by exact_mod_cast hn
  have he := hm.trans (le_mul_of_one_le_right (by positivity) hq)
  apply le_of_sq_le_sq _ (by positivity)
  nlinarith only [he]

end Mott
