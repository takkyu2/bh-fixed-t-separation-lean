module

public import Sweep.TagCoordinates

/-! # A tagged cycle in the exact time-sliced canonical weight -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott.Tags
set_option synthInstance.maxSize 512

open Sweep.Loops
variable {S : Type} [Fintype S] [DecidableEq S] {k p n m N K : ℕ}
    {B : Matrix S S ℝ} {t h w : ℝ}

def tag (k : ℕ) (B : Matrix S S ℝ) (t : ℝ) (u : S → ℕ) : LabelKernel S k :=
  Matrix.of fun a b => Real.exp (-t * price u a) * parallelStep k B t a b

def hybrid (k p : ℕ) (B : Matrix S S ℝ) (h t : ℝ) : Joint (Config S k) S p :=
  Matrix.of fun x y =>
    slice p h B t x.2 y.2 * tag k B t (occupation x.2).val x.1 y.1

theorem hybrid_symmetric (k p : ℕ) (B : Matrix S S ℝ) (h t : ℝ) :
    Symmetric (hybrid k p B h t) := by
  intro a b x y σ
  simp only [entry,hybrid,of_apply,slice_anonymous p h t B x y σ,occupation_comp]

theorem project_hybrid (hp : p ≤ K) (k : ℕ) (B : Matrix S S ℝ) (h t : ℝ) :
    project (hybrid k p B h t) =
      decorate (micro K B h t) (fun z => tag k B t (input z)) p := by
  ext ⟨a,u⟩ ⟨b,v⟩
  simp only [project,decorate,of_apply,forgetWire_apply,entry,hybrid,occupation_place]
  rw [← sum_mul,← forgetWire_apply,forgetWire_draw B h t u v hp,sum_mul]
  refine sum_congr rfl fun z _ => ?_
  change _ = (if input z = u.val ∧ arrive z = v.val then drawWeight B h t z else 0) *
    tag k B t (input z) a b
  split_ifs with hz
  · rw [hz.1]
  · simp

theorem hybrid_eq (e : Index k p ≃ Fin N) (B : Matrix S S ℝ) (h t : ℝ) :
    (slice N h B t).submatrix (bundle S e) (bundle S e) =
      Real.exp (t*(1/2+h)*k) • hybrid k p B h t := by
  ext ⟨a,x⟩ ⟨b,y⟩
  simp only [submatrix_apply,Matrix.smul_apply,smul_eq_mul,hybrid,tag,of_apply,slice_apply,
    split_energy,split_hop]
  rw [show -t * (diagonalEnergy h (occupation x) + price (occupation x).val a - (1/2+h)*k) =
    t*(1/2+h)*k + (-t * diagonalEnergy h (occupation x)) + (-t * price (occupation x).val a)
    by ring,Real.exp_add,Real.exp_add]
  ring

end Mott.Tags

