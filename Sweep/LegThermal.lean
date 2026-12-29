module

public import Sweep.LegSlots
public import Sweep.SamplePeriod

/-! # Removal of the time mesh with the two-leg measurement -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Profile
set_option synthInstance.maxSize 512

open BoxGrid Chime Atlas Wind Marked

variable {L J n m H M N C S g u z R b d k₀ j V Q κ l₀ : ℕ} {ℓ : Layout H}
    {h t r w s ε θ q : ℝ}

variable [NeZero L]
set_option exponentiation.threshold 4096


variable {z₀ u₀ L₀ p k m₀ m₁ : ℕ} {hd : 210*g*u ≤ m₁} {hd₀ : 210*g*u₀ ≤ m₀}

variable {C₀ l : ℕ} {b₀ δ Z : ℝ}


open Marks


def signedObservable (K : LabelKernel (Site L) (L^3)) (A : Site L → Site L → ℝ) (k : ℕ) :=
  signedTrace K A k / symTrace K

def signedThermal (L : ℕ) (r β : ℝ) (A : Site L → Site L → ℝ) (k : ℕ) :=
  signedTrace (labelledThermal L r β) A k / _root_.Mott.Z L r β

omit [NeZero L] in
theorem observed_signed (P : MeshLaw (L^3) ((n+1)*(m+1)) (cubicRates L r) h
    (w/((n+1:ℕ):ℝ))) (A : Site L → Site L → ℝ) (k : ℕ) :
    P.law.eval (fun q => signedBias A k (place q.1) q.2) =
      signedObservable (cubicMesh L (m+1) (n+1) r 0 w) A k := by
  rw [← adjust L m n r h w,MeshLaw.law,Weighted.unit_eval,tips_total _ ((slice_anonymous _ _ _ _).pow _),
    signedObservable,signed_wire ((slice_anonymous _ _ _ _).pow _)]
  simp only [Weighted.eval,tips,Fintype.sum_prod_type]

omit [NeZero L] in
theorem to_signed (hL : 0 < L) (M : ℕ) (r w : ℝ) (hr : 0 ≤ r) (hw : 0 ≤ w)
    (A : Site L → Site L → ℝ) (k : ℕ) :
    Tendsto (fun n => signedObservable (cubicMesh L M n r 0 w) A k)
      atTop (𝓝 (signedThermal L r (M*w) A k)) := by
  have htr : Continuous (fun K : LabelKernel (Site L) (L^3) => signedTrace K A k) := by
    unfold signedTrace
    refine Continuous.div_const (continuous_finsetSum _ fun σ _ =>
      continuous_finsetSum _ fun x _ => ?_) _
    exact (continuous_id.matrix_elem x (x ∘ σ)).mul continuous_const
  exact (htr.continuousAt.tendsto.comp (cubicMesh_limit hL M r 0 w)).div
    (mesh_partition hL M r 0 w) (Z_pos L hr (by positivity)).ne'

end Mott.Profile
