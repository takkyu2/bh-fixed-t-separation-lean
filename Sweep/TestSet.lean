module

public import Sweep.MarkCash
public import Mott.StationaryTest

/-! # Spatial test families and squared norms of integrated currents -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Wind.Resolvent
set_option synthInstance.maxSize 512

variable {α : Type} {f g : Perm α} {x y z a b : α}
  {B P C : Finset α} {q d : α → ℝ}


structure TestSet (α : Type) where
  Ω : Type
  law : Weighted Ω
  probe : Ω → α → ℝ

namespace TestSet
variable (G : TestSet α)

def weigh (F : (α → ℝ) → ℝ) := G.law.eval fun k => F (G.probe k)

theorem eval_swap {Ω : Type} (W : Weighted Ω) (F : Ω → (α → ℝ) → ℝ) :
    W.eval (fun a => G.weigh (F a)) = G.weigh (fun q => W.eval (fun a => F a q)) := by
  simp only [weigh,Weighted.eval, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem weigh_add (F H : (α → ℝ) → ℝ) :
    G.weigh (fun q => F q + H q) = G.weigh F + G.weigh H := Weighted.eval_add _ _ _

theorem weigh_sub (F H : (α → ℝ) → ℝ) :
    G.weigh (fun q => F q - H q) = G.weigh F - G.weigh H := Weighted.eval_sub _ _ _

theorem weigh_mul (a : ℝ) (F : (α → ℝ) → ℝ) :
    G.weigh (fun q => a * F q) = a * G.weigh F := Weighted.eval_mul _ _ _

theorem weigh_sum {ι : Type} (T : Finset ι) (F : ι → (α → ℝ) → ℝ) :
    G.weigh (fun q => ∑ i ∈ T, F i q) = ∑ i ∈ T, G.weigh (F i) :=
  G.law.eval_sum T fun i k => F i (G.probe k)

theorem mono {F H : (α → ℝ) → ℝ} (h : ∀ q, F q ≤ H q) : G.weigh F ≤ G.weigh H :=
  G.law.eval_mono fun _ _ => h _

theorem pos {F : (α → ℝ) → ℝ} (h : ∀ q, 0 ≤ F q) : 0 ≤ G.weigh F :=
  G.law.eval_nonneg fun _ _ => h _

def mass (B : Finset α) := G.weigh fun q => flow q B ^ 2

def pairing (B C : Finset α) := G.weigh fun q => flow q B * flow q C

theorem nonneg (B : Finset α) : 0 ≤ G.mass B := G.pos fun _ => sq_nonneg _

theorem cauchy (B C : Finset α) : G.pairing B C ^ 2 ≤ G.mass B * G.mass C :=
  G.law.cauchy (fun k => flow (G.probe k) B) (fun k => flow (G.probe k) C)

theorem joined (h : Disjoint B C) :
    G.mass (B ∪ C) = G.mass B + 2 * G.pairing B C + G.mass C := by
  simp only [mass,pairing,← weigh_mul,← weigh_add,flow,sum_union h]
  exact congrArg G.weigh (funext fun _ => by ring)

theorem union_le (h : Disjoint B C) :
    G.mass (B ∪ C) ≤ 2 * G.mass B + 2 * G.mass C := by
  rw [mass,mass,mass,← weigh_mul,← weigh_mul,← weigh_add]
  exact G.mono fun q => by unfold flow; rw [sum_union h]; linarith only [sq_nonneg ((∑ x ∈ B, q x) - ∑ x ∈ C, q x)]

theorem sdiff_le (h : C ⊆ B) :
    G.mass (B \ C) ≤ 2 * G.mass B + 2 * G.mass C := by
  rw [mass,mass,mass,← weigh_mul,← weigh_mul,← weigh_add]
  refine G.mono fun q => ?_
  simp only [flow,sum_sdiff_eq_sub h]
  linarith only [sq_nonneg ((∑ x ∈ B, q x) + ∑ x ∈ C, q x)]

theorem shift_cost (h : Disjoint B C) :
    2 * (G.mass (B ∪ C) - G.mass B) * G.pairing B C ≤
      10 * G.mass (B ∪ C) * G.mass C + 11 * G.mass C ^ 2 := by
  have hh : G.mass B ≤ 2 * G.mass (B ∪ C) + 2 * G.mass C := by
    simpa only [union_sdiff_cancel_right h] using
      G.sdiff_le (B := B ∪ C) (C := C) subset_union_right
  have hx := mul_le_mul_of_nonneg_right hh (G.nonneg C)
  have he := congrArg (fun a => a * G.pairing B C) (G.joined h)
  linarith only [he,G.cauchy B C,hx,sq_nonneg (G.pairing B C - G.mass C)]

end TestSet

end Mott.Wind.Resolvent
