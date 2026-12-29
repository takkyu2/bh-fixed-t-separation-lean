module

public import Sweep.TagRow
public import Mott.DegreeWeight
public import Mott.DistanceFilm

/-! # A spatial exponential weight for each of the marked coordinates -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott.Tags
set_option synthInstance.maxSize 512

variable {L k n m d K : ℕ} {r t h w β : ℝ}
    {x : Site L} {a b : Config (Site L) k}

theorem price_nonneg (u : Site L → ℕ) (a : Config (Site L) k) : 0 ≤ price u a := by
  unfold price potential
  refine add_nonneg (sum_nonneg fun z _ => ?_) (sum_nonneg fun _ _ => by positivity)
  cases number (occupation a) z with
  | zero => simp
  | succ l => push_cast; ring_nf; positivity

theorem leg_slant (hr : 0 ≤ r) (ht : 0 ≤ t) (x y z : Site L) {α : ℝ} (ha : |α| ≤ k) :
    Real.exp (α * (separation x z:ℝ)) * leg (cubicRates L r) t y z ≤
      Real.exp (α * (separation x y:ℝ)) * leg (cubicRates L (Real.exp k * r)) t y z := by
  have he : Real.exp (α * (separation x z:ℝ)) * cubicRates L r y z ≤
      Real.exp (α * (separation x y:ℝ)) * cubicRates L (Real.exp k * r) y z := by
    rw [cubic_scale,← mul_assoc,← Real.exp_add]
    by_cases hz : cubicRates L r y z = 0
    · simp [hz]
    obtain ⟨hy,hz⟩ := cubic_sep x (supported_traffic (fun _ => r) y z hz)
    have hb : |(separation x z:ℝ) - separation x y| ≤ 1 := by
      rw [abs_sub_le_iff]
      exact ⟨sub_le_iff_le_add'.mpr (by exact_mod_cast hz), sub_le_iff_le_add'.mpr (by exact_mod_cast hy)⟩
    apply mul_le_mul_of_nonneg_right _ (rates_nn hr _ _)
    apply Real.exp_le_exp.mpr
    have hc := (le_abs_self _).trans (le_trans (le_of_eq (abs_mul α _)) (mul_le_mul ha hb
      (abs_nonneg _) (by positivity)))
    linarith
  rw [leg,leg,mul_add,mul_add]
  apply add_le_add
  · by_cases hw : y = z <;> simp [hw]
  simpa only [mul_left_comm t] using mul_le_mul_of_nonneg_left he ht

def slant (x : Site L) (α : Fin k → ℝ) (a : Config (Site L) k) :=
  Real.exp (∑ i, α i * (separation x (a i) : ℝ))

theorem tag_slant (hr : 0 ≤ r) (ht : 0 ≤ t) (x : Site L) {α : Fin k → ℝ}
    (ha : ∀ i, |α i| ≤ k) (u : Site L → ℕ) (a b : Config (Site L) k) :
    slant x α b * tag k (cubicRates L r) t u a b ≤
      slant x α a * parallelStep k (cubicRates L (Real.exp k * r)) t a b := by
  have hp : Real.exp (-t * price u a) ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) (price_nonneg u a))
  have hq : 0 ≤ parallelStep k (cubicRates L r) t a b :=
    prod_nonneg (s := univ) fun i _ => leg_nonneg (rates_nn hr) ht (a i) (b i)
  rw [tag,of_apply]
  refine (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hq hp) (Real.exp_pos _).le).trans ?_
  simp only [slant,Real.exp_sum,parallelStep,of_apply,← prod_mul_distrib]
  exact prod_le_prod₀ (fun i _ => mul_nonneg (Real.exp_pos _).le
    (leg_nonneg (rates_nn hr) ht (a i) (b i))) fun i _ => leg_slant hr ht x _ _ (ha i)

end Mott.Tags

