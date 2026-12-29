module

public import Sweep.SliceMatch

/-! # Orthogonality against every function constant on observation classes -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Weighted
set_option synthInstance.maxSize 512


variable {Ω Ξ A : Type} {P : Weighted Ω} {Q : Weighted Ξ} {W : Weighted A}
  {Z : Ω → A} {Y : Ξ → A} {G : Ω → Prop} {H : Ξ → Prop} {z : A} {b : ℝ}


def labelMean (P : Weighted Ω) (Z : Ω → A) (f : Ω → ℝ) (z : A) :=
  (P.sectionAt Z (fun _ => True) z).eval f

def forecast (P : Weighted Ω) (Z : Ω → A) (f : Ω → ℝ) (x : Ω) :=
  P.labelMean Z f (Z x)

def sees (Z : Ω → A) (f : Ω → ℝ) := ∀ ⦃x y⦄, Z x = Z y → f x = f y

def refines {B : Type} (Z : Ω → A) (Y : Ω → B) := ∀ ⦃x y⦄, Z x = Z y → Y x = Y y

theorem by_label {f : Ω → ℝ} (hf : sees Z f) : ∃ g : A → ℝ, ∀ x, g (Z x) = f x := by
  let g := fun z => if h : ∃ x, Z x = z then f h.choose else 0
  refine ⟨g,fun x => ?_⟩
  have he : ∃ y, Z y = Z x := ⟨x,rfl⟩
  unfold g
  rw [dite_eq_left he]
  exact hf he.choose_spec

theorem labelMean_bound (Z : Ω → A) {f : Ω → ℝ} (hb : 0 ≤ b)
    (hf : ∀ x ∈ P.dom, |f x| ≤ b) (z : A) : |P.labelMean Z f z| ≤ b := by
  let T := P.parts Z (fun _ => True) z
  by_cases ht : 0 < T.total
  · exact T.unit.abs_upper (T.unit_total ht) fun x hx => hf x ((section_mem (P:=P) (Z:=Z) (G:=fun _ => True) (z:=z)).mp hx).1
  change |T.unit.eval f| ≤ _
  rw [unit_eval,le_antisymm (not_lt.mp ht) T.total_nonneg,div_zero,abs_zero]
  exact hb

theorem vanish_if_empty (ht : P.total = 0) (f : Ω → ℝ) : P.eval f = 0 := by
  have he := P.cauchy f (fun _ => 1)
  simp only [mul_one,one_pow,eval_const,ht,mul_zero] at he
  exact sq_eq_zero_iff.mp (le_antisymm he (sq_nonneg _))

theorem centered_label (P : Weighted Ω) (Z : Ω → A) (f : Ω → ℝ) (z : A) :
    (P.parts Z (fun _ => True) z).eval (fun x => f x - P.forecast Z f x) = 0 := by
  let T := P.parts Z (fun _ => True) z
  have he : T.eval (P.forecast Z f) = T.unit.eval f * T.total := by
    rw [← eval_const]
    refine T.eval_congr fun x hx => ?_
    unfold forecast
    rw [((section_mem (P:=P) (Z:=Z) (G:=fun _ => True) (z:=z)).mp hx).2.2]
    rfl
  rw [eval_sub,he,unit_eval]
  by_cases ht : T.total = 0
  · change T.eval f - _ = _
    rw [vanish_if_empty ht,zero_div,zero_mul,sub_self]
  rw [div_mul_cancel₀ _ ht,sub_self]

theorem orthogonal {g : Ω → ℝ} (P : Weighted Ω) (f : Ω → ℝ) (hg : sees Z g) :
    P.eval (fun x => g x * (f x - P.forecast Z f x)) = 0 := by
  obtain ⟨v,hv⟩ := by_label hg
  have he := P.sum_parts Z (fun _ => True) (P.dom.image Z)
    (fun x => f x - P.forecast Z f x) v
  simp only [centered_label,mul_zero,sum_const_zero] at he
  refine Eq.trans ?_ he.symm
  refine P.eval_congr fun x hx => ?_
  rw [ite_eq_left ⟨trivial,mem_image_of_mem Z hx⟩,hv]

end Mott.Weighted
