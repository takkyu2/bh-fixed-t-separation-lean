module

public import Sweep.TwinWords
public import Sweep.BondLimit

/-! # Summation and mesh refinement at each fixed volume -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Wind.Twin
set_option synthInstance.maxSize 512

open NormedSpace
open scoped Matrix.Norms.Operator

variable {L K n m : ℕ} {r B t : ℝ}


def expectation (L : ℕ) (b : Bool) (δ : Site L → Site L → ℝ) (r B : ℝ) :=
  measured b (propagated δ (L^3) 0 B (cubicRates L r)) / Z L r B

theorem exact_reading (b : Bool) (δ : Site L → Site L → ℝ) (hδ : ∀ x, δ x x = 0)
    (u : Pick (L^3) → Event L → ℝ × ℝ)
    (hm : ∀ σ, ∀ C ∈ picks b σ, ∀ x e, rate r B x e ≠ 0 → inputs (L^3) δ C x (advance x e) = u C e)
    (F : ∀ {n}, History L n → ℝ)
    (he : ∀ {n} (a : History L n),
      (∑ C ∈ picks b a.1, meter (along (u C) a.2.2) start finishAt) = F a) :
    HasSum (fun n => ∑ a : History L n, mass r B a * F a) (expectation L b δ r B) := by
  have hu := hasSum_sum (s := univ) (fun σ _ => hasSum_sum (s := picks b σ) (fun C hc =>
    hasSum_sum (s := univ) (fun x _ => jet_mass (hm σ C hc) hδ 0 σ x)))
  have hs (n : ℕ) (σ : Wiring (L^3)) :
      (∑ C ∈ picks b σ, ∑ x : Named L, ∑ w : Word L n,
        mass r B (σ,x,w) * meter (along (u C) w) start finishAt) =
      ∑ x : Named L, ∑ w : Word L n, mass r B (σ,x,w) * F (σ,x,w) := by
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun w _ => ?_
    rw [← mul_sum,← he]
  simpa only [History,Fintype.sum_prod_type,expectation,measured,hs,div_div,sum_div] using hu

def reading (b : Bool) (δ : Site L → Site L → ℝ) (hp : L^3 ≤ K) (n m : ℕ)
    {w : ℝ} (hr : 0 ≤ r) (hw : 0 ≤ w) :=
  (actual hp n m 0 (cubic_positive (L := L) hr) (div_nonneg hw (by positivity :
    0 ≤ ((n+1:ℕ):ℝ)))).eval (fun a => statistic b (filmD hp δ a.1) (dial a.2) ^ 2)

theorem refinement (hL : 3 ≤ L) (b : Bool) (δ : Site L → Site L → ℝ)
    (hδ : ∀ x, δ x x = 0) (hp : L^3 ≤ K) (m : ℕ) {w : ℝ} (hr : 0 ≤ r) (hw : 0 ≤ w) :
    Tendsto (fun n => reading b δ hp n m hr hw) atTop
      (𝓝 (expectation L b δ r (((m+1:ℕ):ℝ)*w))) := by
  have : NeZero L := ⟨by omega⟩
  have hu := (continuous_measured (p := L^3) (S := Site L) b).continuousAt.tendsto.comp
    (meshed_limit hδ (L^3) m 0 w (cubicRates L r))
  have hz := (mesh_partition (by omega : 0 < L) (m+1) r 0 w).comp (tendsto_add_atTop_nat 1)
  have hd := hu.div hz (Z_pos L hr (by positivity)).ne'
  simp only [reading,actual_square]
  exact hd

theorem reading_eq (b : Bool) (δ : Site L → Site L → ℝ) (hp : L^3 ≤ K) (n m : ℕ)
    {w : ℝ} (hr : 0 ≤ r) (hw : 0 ≤ w) :
    reading b δ hp n m hr hw = (Full.bondLaw L K n m hr hw).eval fun z =>
      (spool hp z).eval fun π => statistic b (filmD hp δ z) (dial π) ^ 2 := by
  rw [reading,actual_eval,Full.bondLaw,Weighted.unit_eval]

end Mott.Wind.Twin
