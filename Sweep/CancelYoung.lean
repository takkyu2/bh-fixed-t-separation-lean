module

public import Sweep.BraidControl

/-! # Quadratic costs of two changing arc rewards and of prematurely stopped prefixes -/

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


theorem young_pair {t : ℝ} (ht : 0 < t) (a b : ℝ) :
    |a| * |b| ≤ t*a^2 + t⁻¹*b^2 := by
  apply le_of_mul_le_mul_left _ ht
  rw [mul_add,← mul_assoc t t⁻¹,mul_inv_cancel₀ ht.ne',one_mul]
  nlinarith only [sq_nonneg (t*|a|-|b|),sq_abs a,sq_abs b,
    mul_nonneg ht.le (mul_nonneg (abs_nonneg a) (abs_nonneg b)),
    congrArg (fun d => t^2*d) (sq_abs a)]

theorem product_shift {t a b a' b' h j : ℝ} (ht : 0 < t) (hu : t ≤ 1)
    (ha : |a'-a| ≤ |h|+|j|) (hb : |b'-b| ≤ |h|+|j|) :
    |a*b-a'*b'| ≤ t*(a^2+b^2) + 6*t⁻¹*(h^2+j^2) := by
  let d := |h|+|j|
  have hd : d^2 ≤ 2*(h^2+j^2) := by
    unfold d; nlinarith only [sq_nonneg (|h|-|j|),sq_abs h,sq_abs j]
  have hp : 1 ≤ t⁻¹ := (one_le_inv₀ ht).mpr hu
  have h₁ : |a*(b'-b)| ≤ t*a^2 + t⁻¹*d^2 := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left hb (abs_nonneg _)).trans
      (by simpa only [abs_of_nonneg (by unfold d; positivity : 0 ≤ d)] using young_pair ht a d)
  have h₂ : |b*(a'-a)| ≤ t*b^2 + t⁻¹*d^2 := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left ha (abs_nonneg _)).trans
      (by simpa only [abs_of_nonneg (by unfold d; positivity : 0 ≤ d)] using young_pair ht b d)
  have h₃ : |(a'-a)*(b'-b)| ≤ t⁻¹*d^2 := by
    rw [abs_mul]
    exact ((mul_le_mul ha hb (abs_nonneg _) (by positivity)).trans_eq (sq d).symm).trans
      (le_mul_of_one_le_left (sq_nonneg _) hp)
  rw [abs_sub_comm,show a'*b'-a*b = a*(b'-b)+b*(a'-a)+(a'-a)*(b'-b) by ring]
  refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add h₁ h₂))
    h₃).trans ?_)
  linarith only [mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ t⁻¹)]

theorem stop_one {t : ℝ} (ht : 0 < t) (a b : ℝ) (A : Prop) :
    flag A * |a*b| ≤ t*b^2 + t⁻¹*(flag A * a^2) := by
  by_cases h : A
  · rw [flag_one h,one_mul,one_mul,mul_comm a b,abs_mul]; exact young_pair ht b a
  rw [flag_zero h,zero_mul,zero_mul]; positivity

end Mott.Wind.Resolvent
