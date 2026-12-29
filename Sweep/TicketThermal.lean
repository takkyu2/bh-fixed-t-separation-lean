module

public import Sweep.TicketPrior

/-! # Removing the time mesh for the mixed comparison at fixed volume -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Marked
set_option synthInstance.maxSize 512

open BoxGrid Chime Atlas Wind

variable {L J n m H M N C S g u z R b d k₀ j V Q κ l₀ : ℕ} {ℓ : Layout H}
    {h t r w s ε θ q : ℝ}

variable [NeZero L]
set_option exponentiation.threshold 4096


variable {z₀ u₀ L₀ p k m₀ m₁ : ℕ} {hd : 210*g*u ≤ m₁} {hd₀ : 210*g*u₀ ≤ m₀}

variable {C₀ l : ℕ} {b₀ δ Z : ℝ}

def observable (A : LabelKernel (Site L) (L^3)) (f : Wiring (L^3) → ℝ) :=
  ((∑ σ, insertedTrace A σ * f σ) / (L^3).factorial) / symTrace A

def thermalMean (L : ℕ) (r β : ℝ) (f : Wiring (L^3) → ℝ) :=
  ∑ σ, prob L r β σ * f σ

omit [NeZero L] in
theorem observed (P : MeshLaw (L^3) ((n+1)*(m+1)) (cubicRates L r) h
    (w/((n+1:ℕ):ℝ))) {f : Wiring (L^3) → ℝ} (hf : Central f) :
    P.law.eval (fun q => f q.2) =
      observable (cubicMesh L (m+1) (n+1) r 0 w) f := by
  rw [← adjust L m n r h w,MeshLaw.law,Weighted.unit_eval,tips_total _ ((slice_anonymous _ _ _ _).pow _),
    observable,wire_trace ((slice_anonymous _ _ _ _).pow _) hf]
  simp only [Weighted.eval,tips,Fintype.sum_prod_type]

omit [NeZero L] in
theorem to_thermal (hL : 0 < L) (M : ℕ) (r w : ℝ) (hr : 0 ≤ r) (hw : 0 ≤ w)
    (f : Wiring (L^3) → ℝ) :
    Tendsto (fun n => observable (cubicMesh L M n r 0 w) f)
      atTop (𝓝 (thermalMean L r (M*w) f)) := by
  let test := fun A : LabelKernel (Site L) (L^3) =>
    (∑ σ, insertedTrace A σ * f σ) / (L^3).factorial
  have htr : Continuous test :=
    (continuous_finsetSum _ fun σ _ => (continuous_inserted σ).mul continuous_const).div_const _
  have he : thermalMean L r (M*w) f = test (labelledThermal L r (M*w)) / _root_.Mott.Z L r (M*w) := by
    simp only [thermalMean,prob,test,div_div,sum_div,div_mul_eq_mul_div]
  rw [he]
  exact (htr.continuousAt.tendsto.comp (cubicMesh_limit hL M r 0 w)).div
    (mesh_partition hL M r 0 w) (Z_pos L hr (by positivity)).ne'

omit [NeZero L] in
theorem budget_limit {f g e : ℕ → ℝ} {a b d : ℝ}
    (hf : Tendsto f atTop (𝓝 a)) (hg : Tendsto g atTop (𝓝 b)) (he : Tendsto e atTop (𝓝 d))
    (p C k : ℕ) (c b₀ δ Z ξ : ℝ) :
    Tendsto (fun n => budget p C k c b₀ δ Z ξ (f n) (g n) (e n))
      atTop (𝓝 (budget p C k c b₀ δ Z ξ a b d)) := by
  unfold budget outlay
  exact (Tendsto.const_mul _ ((Tendsto.const_mul _ (tendsto_const_nhds.add
    (Tendsto.const_mul _ ((((hf.sub hg).add (hf.sub hg)).add_const _).add_const _)))).add hf)).add
    (Tendsto.const_mul _ (he.add_const _)) |>.add_const _

end Mott.Marked
