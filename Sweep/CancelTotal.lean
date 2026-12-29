module

public import Sweep.CancelError

/-! # Summing the compensated residual over ordered distinct coarse marks -/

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


def compensated (P U : Finset α) (q : α → ℝ) (n : ℕ) (Λ : ℝ) (c : Toss ι) :=
  ∑ x ∈ P, ∑ y ∈ P.erase x, pairRemainder D P U q n Λ x y c

def earlyTotal (f : Perm α) (P : Finset α) (n : ℕ) (q : α → ℝ) :=
  ∑ x ∈ P, earlyPower f P n q x

def signalTotal (P : Finset α) (q : α → ℝ) (n : ℕ) (c : Toss ι) :=
  ∑ x ∈ P, ∑ y ∈ P.erase x, jointSignal D P q n x y c

theorem earlyTotal_pos (f : Perm α) (P : Finset α) (n : ℕ) (q : α → ℝ) :
    0 ≤ earlyTotal f P n q := sum_nonneg fun _ _ => mul_nonneg (flag_nonneg _) (sq_nonneg _)

omit [Fintype ι] in
theorem signalTotal_pos (P : Finset α) (q : α → ℝ) (n : ℕ) (c : Toss ι) :
    0 ≤ signalTotal D P q n c := sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
  sum_nonneg fun _ _ => mul_nonneg (flag_nonneg _) (add_nonneg (sq_nonneg _) (sq_nonneg _))

theorem compensated_eval (hb : D.Built) (h : P ⊆ U) (q : α → ℝ) (n : ℕ) (Λ : ℝ) :
    (fair ι).law.eval (compensated D P U q n Λ) =
      (fair ι).law.eval (fun c => offDiagonal (D.run c) P q) := by
  unfold compensated offDiagonal
  simp only [Weighted.eval_sum]
  refine sum_congr rfl fun x hx => sum_congr rfl fun y hy => ?_
  exact pair_eval D hb h hx (mem_of_mem_erase hy) (mem_erase.mp hy).1.symm q n Λ

omit [Fintype α] in
theorem ordered_charge (P : Finset α) (a : α → ℝ) (ha : ∀ x, 0 ≤ a x)
    (hP : (#P:ℝ) ≤ δ₀) :
    ∑ x ∈ P, ∑ y ∈ P.erase x, (a x + a y) ≤ 2*δ₀ * ∑ x ∈ P, a x := by
  refine (sum_le_sum (s := P) fun x _ => sum_le_sum_of_subset_of_nonneg (erase_subset x P)
    (f := fun y => a x + a y) fun y _ _ => add_nonneg (ha x) (ha y)).trans ?_
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum]
  linarith only [mul_le_mul_of_nonneg_right hP (sum_nonneg (s := P) fun x _ => ha x)]

theorem compensated_bound (hb : D.Built) (hΛ : 0 < Λ)
    (hn : 0 < n) (ht : 0 < e) (hu : e ≤ 1) (hP : (#P:ℝ) ≤ δ₀)
    {w : ℝ} (hw : 0 ≤ w) (hi : ∀ x ∈ P, ∀ y ∈ P, x ≠ y →
      |intensity D P U n Λ x y c - reachShare (D.run c) P n x * reachShare (D.run c) P n y| ≤ w)
    (q : α → ℝ) :
    |compensated D P U q n Λ c| ≤
      4*δ₀*(w+e)*arcPower (D.run c) P q +
      2*δ₀*e⁻¹*earlyTotal (D.run c) P n q +
      6*e⁻¹*strengthCap α n Λ * signalTotal D P q n c := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun x hx => (abs_sum_le_sum_abs _ _).trans
    (sum_le_sum fun y hy => pair_error D hb hΛ hx (mem_of_mem_erase hy)
      (mem_erase.mp hy).1.symm ht hu hn
      (hi x hx y (mem_of_mem_erase hy) (mem_erase.mp hy).1.symm) q)).trans ?_)
  simp only [sum_add_distrib,← mul_sum,signalTotal,arcCost,earlyTotal,arcPower]
  have h₁ := ordered_charge P (fun x => arc (D.run c) P q x^2) (fun _ => sq_nonneg _) hP
  have h₂ := ordered_charge P (earlyPower (D.run c) P n q)
    (fun _ => mul_nonneg (flag_nonneg _) (sq_nonneg _)) hP
  rw [sum_congr rfl (fun _ _ => sum_add_distrib),sum_add_distrib] at h₁ h₂
  linarith only [mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ 2*(w+e)),
    mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ e⁻¹)]

end Mott.Wind.Resolvent
