module

public import Sweep.SewClose

/-! # A real Gram kernel on closing permutations that fix a label -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep

variable {L n : ℕ} {v g : ℝ}

namespace Kernel


variable {b c C : ℝ} {i k : Label L} {w u : Label L → ℝ}
  {σ τ : Perm L} {K : Matrix (Site L) (Site L) ℝ}

def rename (σ : Perm L) : Config L ≃ Config L where
  toFun x := x ∘ σ
  invFun x := x ∘ σ.symm
  left_inv x := by ext; simp
  right_inv x := by ext; simp

def bulk (L : ℕ) (b v : ℝ) := cloud L b (fun _ : Label L => v)

theorem bulk_symm (b v : ℝ) (L : ℕ) :
    (bulk L b v)ᵀ = bulk L b v := by
  ext x y
  have he (j : Label L) : hit v j y x = hit v j x y := by
    have hf : (∀ i, i ≠ j → y i = x i) ↔ (∀ i, i ≠ j → x i = y i) :=
      forall_congr' fun _ => forall_congr' fun _ => eq_comm
    simp only [hit,hf,single_flip v (y j) (x j)]
    split_ifs <;> rfl
  simp only [bulk,cloud,transpose_apply,of_apply,he]
  by_cases h : x=y
  · subst y; rfl
  simp [h,Ne.symm h]

theorem bulk_rename (b v : ℝ) (σ : Perm L) (x y : Config L) :
    bulk L b v (rename σ x) (rename σ y) = bulk L b v x y := by
  have hp (a : Site L) : population (rename σ x) a = population x a :=
    Equiv.sum_comp σ (fun i => if x i = a then (1:ℝ) else 0)
  have he (i : Label L) : hit v i (rename σ x) (rename σ y) = hit v (σ i) x y := by
    have hf : (∀ j, j ≠ i → rename σ x j = rename σ y j) ↔ (∀ j, j ≠ σ i → x j = y j) := by
      constructor
      · intro h j hj
        obtain ⟨k,rfl⟩ := σ.surjective j
        exact h k (fun e => hj (e ▸ rfl))
      exact fun h j hj => h (σ j) (σ.injective.ne hj)
    simp only [hit,hf]; split_ifs <;> rfl
  simp only [bulk,cloud,of_apply,he,Equiv.sum_comp σ (fun i => hit v i x y),
    interactions,hp,(rename σ).injective.eq_iff]

theorem exp_permute {X : Type} [Fintype X] [DecidableEq X] {A : Matrix X X ℝ}
    (e : X ≃ X) (ha : ∀ x y, A (e x) (e y) = A x y) (x y : X) :
    exp A (e x) (e y) = exp A x y := by
  have h (n : ℕ) (x y : X) : (A^n) (e x) (e y) = (A^n) x y := by
    induction n generalizing y with
    | zero => simp [Matrix.one_apply]
    | succ n ih =>
      rw [pow_succ,Matrix.mul_apply,Matrix.mul_apply,← e.sum_comp]
      simp only [ih,ha]
  rw [← (Mott.matrix_series_entry _ _ _).tsum_eq,← (Mott.matrix_series_entry _ _ _).tsum_eq]
  exact tsum_congr fun n => by rw [h]

def lock (i : Label L) := MulAction.stabilizer (Perm L) i

instance (i : Label L) : Fintype ↥(lock i) := Fintype.ofFinite _

theorem locked (r : lock i) : r.val i = i := r.property

def fixedHeat (b v : ℝ) (i : Label L) (x y : Config L) :=
  ∑ τ : lock i, exp (bulk L b v) x (y ∘ τ.val)

def half (L : ℕ) (b v : ℝ) := exp ((1/2:ℝ) • bulk L b v)

theorem factor_half (b v : ℝ) (x y : Config L) :
    exp (bulk L b v) x y = ∑ z, half L b v x z * half L b v y z := by
  change _ = (half L b v * (half L b v)ᵀ) x y
  rw [half,← Matrix.exp_transpose,transpose_smul,bulk_symm,
    ← Matrix.exp_add_of_commute _ _ (Commute.refl _),← add_smul]
  norm_num

end Kernel
end Sweep
