module

public import Sweep.CancelTotal

/-! # Separating coarse and fine error terms before averaging the dependent marks -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Wind.Resolvent
set_option synthInstance.maxSize 512

variable {α : Type} [Fintype α] {f g : Perm α} {x y z a b : α}
  {B P C : Finset α} {q d : α → ℝ}

variable {ι : Type} [Fintype ι] [DecidableEq ι] (D : Switches ι α)
  {i : ι} {c : Toss ι}


variable {d : Toss ι} {U : Finset α}

open Sweep.Chain
variable {L Q m : ℕ} [NeZero L] {s : α → Site L} {u : α → ℝ}

open Sweep.Current Sweep.Bose
variable {q₃ : Axis → α → ℝ} {R δ : ℝ} {j : Axis}

variable {ρ : ℝ} {F : ℕ}

variable {κ : ℝ}

open Spray
variable (S : Spray α) {J N t k n : ℕ} {r η : ℝ}

open TestSet
open Mott.Marks
variable {l : ℕ} {A T V : Finset α}



variable {Λ e δ₀ : ℝ}

variable {γ E : ℝ}


theorem indicator_young (hγ : 0 < γ) (A : Prop) (p w : ℝ) :
    w * flag A * p ≤ γ*p^2 + γ⁻¹*w^2 * flag A := by
  by_cases h : A
  · rw [flag_one h,mul_one,mul_one,mul_comm w p]
    exact (le_abs_self _).trans (by rw [abs_mul]; exact young_pair hγ p w)
  rw [flag_zero h,mul_zero,mul_zero,zero_mul,add_zero]; positivity

theorem off_gross (f : Perm α) (P : Finset α) (hq : ∀ x, |q x| ≤ 1) :
    |offDiagonal f P q| ≤ (Fintype.card α:ℝ)^4 := by
  have ha (x : α) : |arc f P q x| ≤ Fintype.card α := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have hh (u) : |if nextPin f (insert u P) u = x then q u else 0| ≤ 1 := by
      split
      · exact hq u
      norm_num
    refine (sum_le_sum fun u _ => hh u).trans ?_
    rw [sum_const,nsmul_eq_mul,mul_one]
    exact Nat.cast_le.mpr (card_le_univ _)
  have ht (x y) : |signedPair f P q x y| ≤ (Fintype.card α:ℝ)^2 := by
    rw [signedPair,abs_mul,abs_mul,sign_abs,one_mul,sq]
    exact mul_le_mul (ha x) (ha y) (abs_nonneg _) (Nat.cast_nonneg _)
  have hs (x) : |∑ y ∈ P.erase x, signedPair f P q x y| ≤ (Fintype.card α:ℝ)^3 := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun y _ => ht x y).trans ?_)
    rw [sum_const,nsmul_eq_mul]
    conv_rhs => rw [pow_succ']
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_univ _)) (by positivity)
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun x _ => hs x).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  conv_rhs => rw [pow_succ']
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_univ _)) (by positivity)

def coarseLoss (P : Finset α) (q : α → ℝ) (n : ℕ) (Λ E e γ δ₀ : ℝ) (c : Toss ι) :=
  let f := D.run c
  let A := arcPower f P q
  4*δ₀*(E+e)*A + 4*δ₀*γ*A^2 +
  2*δ₀*e⁻¹*earlyTotal f P n q +
  6*e⁻¹*strengthCap α n Λ * signalTotal D P q n c +
  (Fintype.card α:ℝ)^4 * flag (δ₀ < (#P:ℝ))

def fineLoss (s : α → Site L) (Q m k n : ℕ) (Λ R δ γ δ₀ : ℝ) (U : Finset α) (c : Toss ι) :=
  4*δ₀*γ⁻¹*pairLoss α n Λ ^ 2 * flag (¬roundSafe D s Q m k R δ c U)

omit [Fintype ι] in
theorem coarseLoss_low (hE : 0 ≤ E) (he : 0 ≤ e) (hγ : 0 ≤ γ) (h₀ : 0 ≤ δ₀)
    (hΛ : 0 ≤ Λ) (P : Finset α) (q : α → ℝ) (n : ℕ) (c : Toss ι) :
    (Fintype.card α:ℝ)^4 * flag (δ₀ < (#P:ℝ)) ≤ coarseLoss D P q n Λ E e γ δ₀ c := by
  have hp : 0 ≤ arcPower (D.run c) P q := sum_nonneg fun _ _ => sq_nonneg _
  have ht := earlyTotal_pos (D.run c) P n q
  have hu := signalTotal_pos D P q n c
  unfold coarseLoss
  dsimp only
  exact le_add_of_nonneg_left (by unfold strengthCap; positivity)

end Mott.Wind.Resolvent
