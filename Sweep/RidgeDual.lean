module

public import Sweep.RidgeTail

/-! # Recovering the negative Sobolev norm from purely real affine tests -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Sweep.Chain
set_option synthInstance.maxSize 512

variable {X : Type} [Fintype X] {K A : Matrix X X ℝ}
  {x y : X} {u v : X → ℝ} {n m j : ℕ}

variable {L Q : ℕ} [NeZero L] {s : X → Site L} {b : Site L → X}

open Current
open Mott (separation sep_triangle sep_symm sep_self ringSep ringSep_triangle)
variable {R D t l r : ℕ} {i : Axis} {q : X → ℝ} {v₀ : Site L → ℝ}

variable [DecidableEq X]

variable {q₃ : Axis → X → ℝ} {S : Finset ℕ} {z : ℕ} {d : ℝ} {M : Matrix X X ℝ}

omit [NeZero L] in
theorem real_test_le (f : Site L → ℂ) : testSize (fun x => (f x).re) ≤ sobolev f := by
  have he (z : ℂ) : z.re^2 ≤ ‖z‖^2 := by rw [Current.norm_square]; exact le_add_of_nonneg_right (sq_nonneg _)
  refine add_le_add (mul_le_mul_of_nonneg_left (sum_le_sum fun _ _ => he _) (sq_nonneg _)) ?_
  exact sum_le_sum fun i _ => sum_le_sum fun x _ => by
    simpa only [Current.gradient,Complex.sub_re] using he (Current.gradient f i x)

omit [NeZero L] in
theorem test_scale (f : Site L → ℝ) (c : ℝ) :
    testSize (fun x => c * f x) = c^2 * testSize f := by
  simp only [testSize,grid,square,← mul_sub,mul_pow,← mul_sum]
  ring

def normCost (s : X → Site L) (v : X → ℝ) := neg (collect s (fun x => v x))

omit [DecidableEq X] in
theorem norm_pos (s : X → Site L) (v : X → ℝ) : 0 ≤ normCost s v := norm_nonnegative _

omit [DecidableEq X] in
theorem real_witness (s : X → Site L) (v : X → ℝ) :
    ∃ f : Site L → ℝ, testSize f ≤ normCost s v ∧
      ∑ x, v x * f (s x) = normCost s v := by
  let p : Site L → ℂ := collect s (fun x => v x)
  obtain ⟨he,hh⟩ := testing p
  have hc (z) : starRingEnd ℂ (p z) = p z := by
    simp [p,collect]
  refine ⟨fun z => (witness p z).re,(real_test_le _).trans_eq he,?_⟩
  simp_rw [hc] at hh
  rw [show p = collect s (fun x => (v x:ℂ)) from rfl,collect_pair] at hh
  have ht := congrArg Complex.re hh
  simp only [Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,
    sub_zero] at ht
  exact ht

omit [DecidableEq X] in
theorem from_tests (s : X → Site L) (v : X → ℝ) {a b : ℝ} (hb : 0 < b)
    (h : ∀ f, (∑ x, v x * f (s x)) ≤ a+b*testSize f) : normCost s v ≤ 4*a*b := by
  obtain ⟨f,hf,he⟩ := real_witness s v
  have ht := h (fun z => (1/(2*b)) * f z)
  simp only [mul_left_comm (v _) (1/(2*b)),← mul_sum,he,test_scale] at ht
  field_simp at ht
  linarith only [ht,hf]

end Sweep.Chain
