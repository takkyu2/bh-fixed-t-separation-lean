module

public import Sweep.TagStep

/-! # The inserted trace after separating a rooted cycle -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott.Tags
set_option synthInstance.maxSize 512

open Sweep.Loops
variable {S : Type} [Fintype S] [DecidableEq S] {k p n m N K : ℕ}
    {B : Matrix S S ℝ} {t h w : ℝ}

def turn (S : Type) (k : ℕ) : Equiv.Perm (Config S k) :=
  Equiv.arrowCongr (finRotate k).symm (Equiv.refl S)

omit [Fintype S] [DecidableEq S] in
@[simp] theorem turn_at (a : Config S k) (i : Fin k) :
    turn S k a i = a (finRotate k i) := rfl

omit [Fintype S] [DecidableEq S] in
theorem bundle_seam (e : Index k p ≃ Fin N) (a : Config S k) (x : Config S p) (τ : Wiring p) :
    bundle S e (a,x) ∘ seamPerm e τ = bundle S e (turn S k a,x ∘ τ) := by
  funext l
  obtain ⟨i|j,rfl⟩ := e.surjective l <;> simp [carried]

omit [DecidableEq S] in
theorem seam_trace (e : Index k p ≃ Fin N) (H : LabelKernel S N) :
    (∑ τ : Wiring p, insertedTrace H (seamPerm e τ)) / p.factorial =
      joined (H.submatrix (bundle S e) (bundle S e)) (turn S k) := by
  unfold joined symTrace insertedTrace
  rw [← sum_div,sum_comm (s := (univ : Finset (Config S k)))]
  congr 1
  refine sum_congr rfl fun τ _ => ?_
  rw [← Equiv.sum_comp (bundle S e),Fintype.sum_prod_type]
  simp only [bundle_seam,entry,of_apply,submatrix_apply]

omit [DecidableEq S] in
theorem joined_smul (H : Joint (Config S k) S p) (c : ℝ) (π : Equiv.Perm (Config S k)) :
    joined (c • H) π = c * joined H π := by
  simp only [joined,entry,symTrace,insertedTrace,of_apply,Matrix.smul_apply,smul_eq_mul,
    ← mul_sum,mul_div_assoc]

theorem bundle_pow (e : Index k p ≃ Fin N) (H : LabelKernel S N) (n : ℕ) :
    (H^n).submatrix (bundle S e) (bundle S e) = (H.submatrix (bundle S e) (bundle S e))^n := by
  induction n with
  | zero => rw [pow_zero,pow_zero,submatrix_one_equiv]
  | succ n ih =>
    rw [pow_succ,pow_succ (H.submatrix _ _),← Matrix.submatrix_mul_equiv _ _ _ (bundle S e),ih]

theorem hybrid_mesh (e : Index k p ≃ Fin N) (B : Matrix S S ℝ) (h w : ℝ) (n m : ℕ) :
    (mesh N (m+1) (n+1) h w B).submatrix (bundle S e) (bundle S e) =
      Real.exp ((m+1:ℕ)*w*(1/2+h)*k) •
      ((hybrid k p B h (w / (n+1:ℕ)))^(n+1))^(m+1) := by
  rw [mesh,bundle_pow,bundle_pow,hybrid_eq,smul_pow,smul_pow,← Real.exp_nat_mul,← Real.exp_nat_mul]
  have hn : ((n+1:ℕ):ℝ) ≠ 0 := by positivity
  congr 2
  field_simp

end Mott.Tags

