module

public import Sweep.PinInduction
public import Sweep.ParcelBudget

/-! # Uniform regularity at every scale of a growing nested tiling -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Tags
set_option synthInstance.maxSize 512

open Patch Catalogue
variable {R L k n m d K : ℕ} {r t h w β ε b : ℝ}
  {x y : Site L}

variable (P : MeshLaw (L^3) ((n+1)*(m+1)) (cubicRates L r) b (w/((n+1:ℕ):ℝ)))


open Profile BoxGrid Atlas
variable {δ η : ℝ} {H : ℕ} {ℓ : Layout H}

theorem abs_of_square {Ω : Type} {Y : Weighted Ω} {f : Ω → ℝ} (hy : Y.total = 1)
    (hd : 0 < δ) (hh : Y.eval (fun q => (f q)^2) ≤ δ^2) :
    Y.eval (fun q => |f q|) ≤ δ := by
  have h := Y.eval_mono (f := fun q => (2*δ)*|f q|) (g := fun q => (f q)^2 + δ^2)
    (fun q _ => by nlinarith only [sq_nonneg (|f q| - δ),sq_abs (f q)])
  rw [Weighted.eval_mul,Weighted.eval_add,Weighted.const_eval _ hy] at h
  apply le_of_mul_le_mul_left _ hd
  linarith only [h,hh]

theorem subvolume [NeZero L] {A : Weighted (Site L)} (ha : A.total = 1) (hd : 0 < δ)
    (ho : quiet P.law A (occupancy L) δ)
    (hc : quiet P.law A (censusAt k L) (δ^2)) :
    P.law.eval (fun q => (q.localMass 0 A - 1)^2) ≤ δ ∧
    P.law.eval (fun q => |q.localMass k A - P.law.eval (fun r => Marked.mass k r.2)|) ≤ δ := by
  have hm : P.law.eval (fun q => A.eval (occupancy L q)) = 1 := by
    rw [P.law.eval_swap]
    simp only [occupancy,site_one,Weighted.const_eval _ ha]
  have he := ho.centered P.total
  rw [hm] at he
  simp only [← stock_zero]
  refine ⟨he,abs_of_square P.total hd ?_⟩
  rw [← Marked.mass_mean P ha]
  exact hc.centered P.total

theorem regular_tail (m k : ℕ) (hr : 0 ≤ r) (ha : RateOK r w) (hw : 512 ≤ w) (hd : 0 < δ) :
    ∃ Z : ℕ, ∀ᶠ L : ℕ in atTop, ∀ [NeZero L] {n H l : ℕ} {b : ℝ} (ℓ : Layout H)
      (P : MeshLaw (L^3) ((n+1)*(m+1)) (cubicRates L r) b (w/((n+1:ℕ):ℝ))),
      ℓ.zoned L → Z ≤ ℓ.sideAt l →
      regular P.law ℓ l k (P.law.eval (fun q => Marked.mass k q.2)) δ := by
  obtain ⟨η,hη,h₁⟩ := steady_stock m hr ha hw δ hd
  obtain ⟨μ,hμ,h₂⟩ := steady_census m k hr ha hw (δ^2) (by positivity)
  have hm := lt_min hη hμ
  obtain ⟨Z,hZ⟩ := exists_nat_gt (1/min η μ)
  refine ⟨Z,?_⟩
  filter_upwards [h₁,h₂] with L h₁' h₂'
  intro inst n H l b ℓ P hz hl a hla had i
  have hs : Z ≤ ℓ.sideAt a := hl.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right ℓ.base_pos hla))
  have he : 1/(ℓ.sideAt a:ℝ)^3 ≤ min η μ := by
    rw [div_le_iff₀ (pow_pos (Nat.cast_pos.mpr (ℓ.side_pos a)) 3),mul_comm]
    apply (div_le_iff₀ hm).mp
    rw [← Nat.cast_pow]
    exact hZ.le.trans (Nat.cast_le.mpr (hs.trans (Nat.le_self_pow (by decide) _)))
  have hf := (compare_size hz had he).2 i
  exact subvolume P (boxLaw_total _ _ _) hd
    (h₁' P _ (boxLaw_total _ _ _) (fun x => (hf x).trans (min_le_left _ _)))
    (h₂' P _ (boxLaw_total _ _ _) (fun x => (hf x).trans (min_le_right _ _)))

end Mott.Tags
