module

public import Sweep.Transfer

/-! # First exits from a spatial region throughout the ordered product -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott.Tags
set_option synthInstance.maxSize 512

variable {I A : Type} [Fintype I] [DecidableEq I] {n m : ℕ} {E F : I → ℝ} {D : ℝ}
    {U V H U' V' H' : Matrix I I ℝ}

def trim (P : I → Prop) (W : Matrix I I ℝ) : Matrix I I ℝ :=
  Matrix.of fun a b => if P a ∧ P b then W a b else 0

omit [DecidableEq I] [Fintype I] in
theorem trim_eq (P : I → Prop) (W : Matrix I I ℝ) (a b : I) :
    trim P W a b = if P a ∧ P b then W a b else 0 := rfl

omit [DecidableEq I] [Fintype I] in
theorem one_step {P : I → Prop} (he : ∀ i, 0 ≤ E i) (hf : ∀ i, 0 ≤ F i)
    (hx : ∀ i, ¬ P i → D ≤ F i) (hu : ∀ i j, 0 ≤ U i j) (hh : ∀ i j, 0 ≤ H i j)
    (h₀ : ∀ i j, E j * U i j ≤ E i * H i j)
    (h₁ : ∀ i j, E j * F j * U i j ≤ E i * F i * H i j) : Transfer E F D U (trim P U) H := by
  refine ⟨fun i j => ?_,fun i j => ?_,hh,h₀,fun i j => ?_⟩
  · rw [trim_eq]; split <;> simp [hu]
  · rw [trim_eq]; split <;> simp [hu]
  rw [trim_eq]
  split
  · simpa only [sub_self,mul_zero,zero_add,mul_assoc] using h₁ i j
  next h =>
    rw [sub_zero,mul_zero,add_zero]
    by_cases hi : P i
    · refine le_trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (hx j (fun e => h ⟨hi,e⟩)) (hu i j)) (he j)) ?_
      rw [← mul_assoc]
      exact h₁ i j
    calc
      _ ≤ E j * (F i * U i j) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hx i hi) (hu i j)) (he j)
      _ = F i * (E j * U i j) := by ring
      _ ≤ F i * (E i * H i j) := mul_le_mul_of_nonneg_left (h₀ i j) (hf i)
      _ = _ := by ring

theorem run_paid (hd : 0 ≤ D) {T R : A → Matrix I I ℝ}
    (ha : ∀ a, Transfer E F D (T a) (R a) H) (u : Fin (n+1) → A) :
    Transfer E F D (run T u) (run R u) (H^(n+1)) := by
  induction n with
  | zero => rw [run_single,run_single,pow_one]; exact ha _
  | succ n ih =>
    rw [← Fin.cons_self_tail u,run_cons,run_cons,pow_succ']
    exact Transfer.mul hd (ha _) (ih _)

end Mott.Tags

