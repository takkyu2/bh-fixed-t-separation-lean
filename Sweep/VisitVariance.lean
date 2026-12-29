module

public import Sweep.Visit

/-! # Stationarity for weights with no mutual influence -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott
set_option synthInstance.maxSize 512


variable {E U Ω : Type} {n m k L : ℕ}

variable {ι Γ : Type} {P : Weighted Ω} {x : Ω → Γ} {f : ι → Γ → Γ}
  {a b : ι → Ω → ℝ} {W : ι → Γ → ℝ} {i j : ι} {H K : ℝ}

variable [Fintype ι] 



structure Exclusive (f : ι → Γ → Γ) (W : ι → Γ → ℝ) (K : ℝ) : Prop where
  positive : 0 ≤ K
  bound : ∀ i z, |W i z| ≤ K
  cross : ∀ i j z, (W i (f j z) - W i z) * (W j (f i z) - W j z) = 0

namespace Operations

theorem exclusive_row (h : Operations P x f a b H) (hw : Exclusive f W K)
    (hp : P.total = 1) (i : ι) :
    (∑ j, P.eval (fun u => signal x f a b W i u * signal x f a b W j u)) ≤ cost H K 0 := by
  rw [sum_eq_single_of_mem i (mem_univ _),cost,Nat.cast_zero,mul_zero,add_zero]
  · refine P.eval_upper hp fun u _ => ?_
    rw [← sq,← sq_abs]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ _
    unfold signal
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_mul,add_mul]
    have hn := (abs_nonneg _).trans (h.after i u)
    exact add_le_add (mul_le_mul (h.after _ _) (hw.bound _ _) (abs_nonneg _) hn)
      (mul_le_mul (h.before _ _) (hw.bound _ _) (abs_nonneg _) zero_le_one)
  intro j _ hn
  rw [h.cross hn.symm W]
  simp only [hw.cross,mul_zero,Weighted.eval_const,zero_mul]

theorem exclusive_variance (h : Operations P x f a b H) (hw : Exclusive f W K)
    (hp : P.total = 1) :
    P.eval (fun u => (∑ i, signal x f a b W i u)^2) ≤ (Fintype.card ι:ℝ) * cost H K 0 := by
  simp only [sq,sum_mul_sum,P.eval_sum]
  simpa only [sum_const,nsmul_eq_mul,card_univ] using sum_le_sum (s := univ)
    fun i _ => h.exclusive_row hw hp i

theorem orthogonal_drift {N : Γ → ℝ} {T δ : ℝ}
    (h : Operations P x f a b H) (hw : Exclusive f W K)
    (hp : P.total = 1) (hN : ∀ z, |N z| ≤ T) (hd : 0 ≤ δ)
    (hc : T^2 * cost H K 0 ≤ δ^2 * Fintype.card ι) :
    |P.eval (fun u => ∑ i, a i u * W i (x u) * (N (f i (x u)) - N (x u)))| ≤
      δ * Fintype.card ι := by
  let Y := fun u => ∑ i, signal x f a b W i u
  have ht : P.eval (fun u => (N (x u))^2) ≤ T^2 := by
    apply P.eval_upper hp
    intro u _
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hN _) 2
  have he : P.eval (fun u => ∑ i, a i u * W i (x u) * (N (f i (x u)) - N (x u))) =
      P.eval (fun u => N (x u) * Y u) := by
    simp only [Y,mul_sum,P.eval_sum,h.paired]
  rw [he]
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,mul_pow]
  refine (P.cauchy (fun u => N (x u)) Y).trans ((mul_le_mul ht (h.exclusive_variance hw hp)
    (P.eval_nonneg (fun _ _ => sq_nonneg _)) (sq_nonneg _)).trans ?_)
  rw [mul_left_comm (T^2),sq (Fintype.card ι:ℝ),← mul_assoc (δ^2),mul_comm _ (Fintype.card ι:ℝ)]
  exact mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg _)


end Operations

end Mott
