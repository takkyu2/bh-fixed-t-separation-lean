module

public import Sweep.TagComparison

/-! # Order properties of normalized marked charges and a product inequality -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott.Catalogue
set_option synthInstance.maxSize 512

variable {V Ω : Type} [DecidableEq V] [DecidableEq Ω] [Fintype Ω] [Fintype V]
  (F : Catalogue V Ω) {w w' : Ω → ℝ} {Q : Ω → ℤ}
  {D E T S : Finset V} {A : Finset Ω} {p : Ω} {x : V}


variable {f g : Finset Ω → ℝ} {b c : ℝ} {k : ℤ}

theorem marked_square {I : Type} [Fintype I] (w : Ω → ℝ) (Q : Ω → ℤ) (k : ℤ)
    (u : I → Finset Ω → ℝ) :
    F.marked w Q k (fun Z => (∑ i, u i Z)^2) =
      ∑ i, ∑ j, F.marked w Q k (fun Z => u i Z * u j Z) := by
  simp only [sq,sum_mul,mul_sum,F.marked_sum]
  exact sum_comm

theorem marked_mono (hw : ∀ p, 0 ≤ w p) (Q : Ω → ℤ) (k : ℤ) (he : ∀ A, f A ≤ g A) :
    F.marked w Q k f ≤ F.marked w Q k g :=
  div_le_div_of_nonneg_right (F.massOn_le hw fun A _ =>
    mul_le_mul_of_nonneg_left (he A) (flag_nonneg _)) (F.coeff_nonneg hw _ _ _)

theorem marked_scale (w : Ω → ℝ) (Q : Ω → ℤ) (k : ℤ) (b : ℝ) (f : Finset Ω → ℝ) :
    F.marked w Q k (fun Z => b * f Z) = b * F.marked w Q k f := by
  simp only [marked,massOn,mul_sum,← mul_div_assoc]
  congr 1
  exact sum_congr rfl fun _ _ => by ring

theorem marked_pos (hw : ∀ p, 0 ≤ w p) (Q : Ω → ℤ) (k : ℤ) (he : ∀ A, 0 ≤ f A) :
    0 ≤ F.marked w Q k f := by
  have hh := F.marked_mono hw Q k (f := fun _ => 0) he
  simpa only [marked,mul_zero,massOn_const,zero_div] using hh

theorem marked_unit (hw : ∀ p, 0 ≤ w p)
    (hc : F.coeff w Q univ k ≤ c * F.coeff w Q univ 0) (he : ∀ A, f A ≤ 1) :
    F.marked w Q k f ≤ c := by
  refine (F.marked_mono hw Q k (g := fun _ => 1) he).trans ?_
  rw [← F.read_fixed,F.fixed_value]
  exact (div_le_iff₀ (zero_lt_one.trans_le (F.coeff_zero hw Q univ))).mpr hc

omit [Fintype V] in
theorem local_unit (hw : ∀ p, 0 ≤ w p) (hf : ∀ A, f A ∈ Set.Icc (0:ℝ) 1) :
    F.localMean w D f ∈ Set.Icc (0:ℝ) 1 := by
  have hp := F.massOn_le (D := D) (g := fun _ => 0) (k := f) hw (fun A _ => (hf A).1)
  rw [massOn_const,mul_zero] at hp
  exact ⟨div_nonneg hp (F.partition_pos hw D).le,(le_abs_self _).trans (F.local_bound_one hw hf)⟩

theorem from_product {x y X Y z δ η : ℝ}
    (hx : x ∈ Set.Icc (0:ℝ) c)
    (hY : Y ∈ Set.Icc (0:ℝ) 1)
    (hx' : |x-X| ≤ δ) (hy' : |y-Y| ≤ δ) (hz : |z-X*Y| ≤ η) :
    z ≤ x*y + (η + δ*(c+1)) := by
  have he : 0 ≤ δ := (abs_nonneg _).trans hx'
  have h₁ := mul_le_mul_of_nonneg_right (neg_le.mp (abs_le.mp hx').1) hY.1
  have h₂ := mul_le_mul_of_nonneg_left (neg_le.mp (abs_le.mp hy').1) hx.1
  linarith only [h₁,h₂,(abs_le.mp hz).2,mul_le_mul_of_nonneg_left hx.2 he,
    mul_le_mul_of_nonneg_left hY.2 he]

end Mott.Catalogue

