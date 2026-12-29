module

public import Sweep.Bead
public import Sweep.SprayMiss
public import Sweep.SprayDraw

/-! # Deviation of the marked physical mass, between two cycle length cutoffs -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Wind.Resolvent.Bead
set_option synthInstance.maxSize 512

variable {α : Type} [Fintype α] {p n m d k : ℕ} {x y : α} {f : Perm α}
  {P C : Finset α} {Z : Fin p ↪ α} {σ : Wiring p} {r t : ℝ}
open Spray

variable (S : Spray α) {z : ℝ}


theorem large_reach (hr : ∀ x, S.p x = r) (hp : 0 ≤ r)
    (h : SectionOf f σ Z) (hz : 0 < z) (ht : z ≤ ((k:ℝ)+1) * r) (i : Fin p) :
    (if k < (orbit σ i).card then (1:ℝ) else 0) ≤ S.reach f (Z i) + z⁻¹ := by
  obtain ⟨h₁,h₂⟩ := S.unit f (Z i)
  split
  swap; · positivity
  rename_i hi
  have hu := S.miss f (Z i) ((orbit σ i).image Z) (fun x hx => by
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    exact ((h i j).mpr (mem_filter.mp hj).2).symm)
  simp only [hr,sum_const,nsmul_eq_mul,card_image_of_injective _ Z.injective] at hu
  have hc : ((k:ℝ)+1) ≤ (orbit σ i).card := by exact_mod_cast hi
  have hv := ht.trans (mul_le_mul_of_nonneg_right hc hp)
  rw [← sub_le_iff_le_add',← one_div,le_div_iff₀ hz,mul_comm]
  have hh := mul_le_mul_of_nonneg_right hv (sub_nonneg.mpr h₂)
  exact hh.trans hu

theorem included_lower (hr : ∀ x, S.p x = r) (hp : 0 ≤ r)
    (h : SectionOf f σ Z) (hz : 0 < z) (ht : z ≤ ((k:ℝ)+1) * r) :
    number k σ ≤ S.law.eval (fun y => included f Z (marks y)) + p*z⁻¹ := by
  simp_rw [included_eq]
  rw [Weighted.eval_sum]
  have hh := sum_le_sum (s := univ) fun i _ => large_reach S hr hp h hz ht i
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin] at hh
  exact hh

theorem center_bound {A U V t b : ℝ} (hb : 0 ≤ b) (h : A ≤ U + b) :
    |A-t| ≤ 2*|U-t| + |V-t| + 2*b + (V-A) := by
  have h₁ := le_abs_self (U-t)
  have h₂ := le_abs_self (t-V)
  rw [abs_sub_comm] at h₂
  rw [abs_le]
  constructor <;> linarith only [hb,h,h₁,h₂,abs_nonneg (U-t)]

def deviation (j k : ℕ) (t : ℝ) (σ : Wiring p) :=
  2*|number j σ - p*t| + |number k σ - p*t|

theorem deviation_nn (j k : ℕ) (t : ℝ) (σ : Wiring p) : 0 ≤ deviation j k t σ :=
  by unfold deviation; positivity

def error (f : Perm α) (Z : Fin p ↪ α) (t : ℝ) (P : Finset α) :=
  |included f Z P - p*t|

theorem error_cap (h₁ : 0 ≤ t) (h₂ : t ≤ 1) (f : Perm α) (Z : Fin p ↪ α) (P : Finset α) :
    error f Z t P ≤ (p:ℝ) := by
  obtain ⟨h₃,h₄⟩ := included_bounds f Z P
  have h₅ : (p:ℝ)*t ≤ p := mul_le_of_le_one_right (Nat.cast_nonneg _) h₂
  exact abs_le.mpr ⟨by linarith only [h₃,h₅],(sub_le_self _ (by positivity)).trans h₄⟩

theorem error_mean (hr : ∀ x, S.p x = r) (hp : 0 ≤ r)
    (h : SectionOf f σ Z) (hz : 0 < z) (ht : z ≤ ((k:ℝ)+1) * r) (j : ℕ) (t : ℝ) :
    S.law.eval (fun y => error f Z t (marks y)) ≤
      deviation j k t σ + (2*(Fintype.card α*r)*j + p*z⁻¹) := by
  have hh := included_lower S hr hp h hz ht
  have he := S.law.eval_mono fun y _ => center_bound (t := p*t) (V := number k σ)
    (by positivity : 0 ≤ ((marks y).card:ℝ)*j) (included_upper h (marks y) j)
  simp only [Weighted.eval_add,Weighted.eval_sub,Weighted.eval_mul,Weighted.eval_right,
    Weighted.const_eval _ S.total,Spray.Fits.size_law,hr,sum_const,nsmul_eq_mul,card_univ] at he
  unfold error deviation
  linarith only [he,hh]

end Mott.Wind.Resolvent.Bead
