module

public import Sweep.PinRoots
public import Sweep.PairSeam

/-! # Taking the symmetric trace with a local test on the marked coordinates -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Tags
set_option synthInstance.maxSize 512

open Sweep.Loops
variable {S : Type} [Fintype S] [DecidableEq S] {k p n m N K q : ℕ}
    {B : Matrix S S ℝ} {t h w : ℝ}

variable {A I : Type} [Fintype A] [Fintype I] [DecidableEq I] {R : Record S A}

def inspect (H : Joint I S p) (π : Equiv.Perm I) (a : I → ℝ) :=
  ∑ i, symTrace (entry H i (π i)) * a i

def visit (W : Matrix I I ℝ) (π : Equiv.Perm I) (a : I → ℝ) := ∑ i, W i (π i) * a i

omit [DecidableEq I] in
theorem inspect_eq {H : Joint I S p} (h : R.Preserves)
    {D : A → Matrix I I ℝ} (hs : Symmetric H) (he : project H = decorate R D p)
    (π : Equiv.Perm I) (q : I → ℝ) :
    inspect H π q = ∑ a, pinned R p a * visit (D a) π q := by
  unfold inspect visit
  simp only [forgetWire_trace (hs _ _),trace,diag_apply,pinned_eq h,mul_sum]
  rw [sum_comm (s := (univ : Finset A))]
  refine sum_congr rfl fun i _ => ?_
  simp only [← mul_assoc,← sum_mul]
  congr 1
  simp only [sum_mul]
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun u _ => congrArg (fun A => A (i,u) (π i,u)) he

theorem inspect_block {H : Joint I S p} (h : R.Preserves)
    {D : A → Matrix I I ℝ} (hs : Symmetric H) (he : project H = decorate R D p)
    (π : Equiv.Perm I) (q : I → ℝ) (n m : ℕ) :
    inspect ((H^(n+1))^(m+1)) π q =
      ∑ a, pinned ((R.block n).block m) p a * visit (run (run D) a) π q := by
  refine inspect_eq ((h.block n).block m) ((hs.pow _).pow _) ?_ _ _
  rw [project_pow (hs.pow _),project_pow hs,he,decorate_pow (h.block _),decorate_pow h]

omit [DecidableEq S] [DecidableEq I] in
theorem inspect_smul (H : Joint I S p) (c : ℝ) (π : Equiv.Perm I) (q : I → ℝ) :
    inspect (c • H) π q = c * inspect H π q := by
  unfold inspect
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [entry,symTrace,insertedTrace,of_apply,Matrix.smul_apply,smul_eq_mul,
    ← mul_sum,mul_div_assoc,mul_assoc]

def view (H : LabelKernel S N) (σ : Wiring N) (a : Config S N → ℝ) :=
  ∑ z, H z (z ∘ σ) * a z

omit [DecidableEq S] in
theorem view_eq (H : LabelKernel S N) (e : Index k p ≃ Fin N)
    (u : Wiring p → Wiring N) (π : Equiv.Perm (Config S k))
    (a : Config S N → ℝ) (b : Config S k → ℝ)
    (ha : ∀ i x, a (bundle S e (i,x)) = b i)
    (hu : ∀ i x τ, bundle S e (i,x) ∘ u τ = bundle S e (π i,x ∘ τ)) :
    (∑ τ : Wiring p, view H (u τ) a) / p.factorial =
      inspect (H.submatrix (bundle S e) (bundle S e)) π b := by
  unfold inspect symTrace insertedTrace
  simp only [div_mul_eq_mul_div,← sum_div,sum_mul]
  rw [sum_comm (s := (univ : Finset (Config S k)))]
  congr 1
  refine sum_congr rfl fun τ _ => ?_
  rw [view,← Equiv.sum_comp (bundle S e),Fintype.sum_prod_type]
  simp only [hu,ha,entry,of_apply,submatrix_apply]

end Mott.Tags
