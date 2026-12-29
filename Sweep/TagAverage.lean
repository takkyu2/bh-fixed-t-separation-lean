module

public import Sweep.BagScale

/-! # Sums and absolute errors for marked sector expectations -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott.Catalogue
set_option synthInstance.maxSize 512

variable {V Ω : Type} [DecidableEq V] [DecidableEq Ω] [Fintype Ω] [Fintype V]
  (F : Catalogue V Ω) {w : Ω → ℝ} {Q : Ω → ℤ} {k : ℤ} {c b u : ℝ}
  {D : Finset V} {f g : Finset Ω → ℝ}

theorem marked_sum (w : Ω → ℝ) (Q : Ω → ℤ) (k : ℤ) {I : Type} [Fintype I]
    (f : I → Finset Ω → ℝ) :
    F.marked w Q k (fun A => ∑ i, f i A) = ∑ i, F.marked w Q k (f i) := by
  simp only [marked,massOn,mul_sum,← sum_div]
  congr 1
  exact sum_comm

theorem marked_error (hw : ∀ p, 0 ≤ w p) (hr : F.coeff w Q univ k ≤ c * F.coeff w Q univ 0)
    (hu : 0 ≤ u) (he : ∀ A, |f A - b * g A| ≤ u) :
    |F.marked w Q k f - b * F.marked w Q k g| ≤ u * c := by
  have hz := zero_lt_one.trans_le (F.coeff_zero hw Q univ)
  rw [marked,marked,← mul_div_assoc,← sub_div,abs_div,abs_of_pos hz,div_le_iff₀ hz,mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hr hu)
  simp only [coeff,massOn,mul_sum,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun A _ => ?_)
  let z := (∏ p ∈ A, w p) * flag (charge Q A = k)
  have hp : 0 ≤ z := mul_nonneg (prod_nonneg fun p _ => hw _) (flag_nonneg _)
  calc
    _ = |(f A - b * g A) * z| := by unfold z; congr 1; ring
    _ ≤ u * z := by rw [abs_mul,abs_of_nonneg hp]; exact mul_le_mul_of_nonneg_right (he A) hp

omit [Fintype V] in
theorem local_bound_one (hw : ∀ p, 0 ≤ w p) (hf : ∀ A, f A ∈ Set.Icc (0:ℝ) 1) :
    |F.localMean w D f| ≤ 1 := by
  have hh := F.partition_pos hw D
  rw [localMean,abs_div,abs_of_pos hh,div_le_one hh]
  have h₀ := F.massOn_le (D := D) (g := fun _ => 0) (k := f) hw (fun A _ => (hf A).1)
  rw [massOn_const,mul_zero] at h₀
  rw [abs_of_nonneg h₀]
  simpa only [massOn_const,mul_one] using
    F.massOn_le (D := D) (g := f) (k := fun _ => 1) hw (fun A _ => (hf A).2)

end Mott.Catalogue

