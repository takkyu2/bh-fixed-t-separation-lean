module

public import Sweep.BlurPass

/-! # Accumulating the retained displacements at their source sites -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Spatial
set_option synthInstance.maxSize 512


open Sweep.Current Sweep.Bose ComplexConjugate
variable {L a : ℕ} [NeZero L] [NeZero a] {x y k : Site L} {R : ℝ}

open Sweep.Chain Wind Wind.Resolvent
variable {X : Type} [Fintype X] {s : X → Site L} {q : X → ℝ} {q₃ : Axis → X → ℝ}


omit [NeZero L] [Fintype X] in
theorem real_collect {Y : Type} [Fintype Y] (s : Y → Site L) (q : Y → ℝ) (x : Site L) :
    (↑(∑ z ∈ univ with s z = x, q z) : ℂ) = collect s (fun z => q z) x := by
  rw [Complex.ofReal_sum,collect]

def stream (s : X → Site L) (q : X → ℝ) (B : Finset X) (u : Site L) :=
  ∑ z ∈ univ.filter (fun z : B => s z = u), q z

omit [NeZero L] [Fintype X] in
theorem stream_complex (s : X → Site L) (q : X → ℝ) (B : Finset X) :
    (fun x => (stream s q B x:ℂ)) = collect (Resolvent.place s B) (fun z => q z) := by
  funext x
  exact real_collect (Resolvent.place s B) (fun z => q z) x

omit [NeZero L] in
theorem stream_size (s : X → Site L) (hq : ∀ x, |q x| ≤ 1) (B : Finset X) (u : Site L) :
    |stream s q B u| ≤ countAt s u := by
  unfold stream
  refine (abs_sum_le_sum_abs (fun z : B => q z) _).trans ((sum_le_card_nsmul _ (fun z : B => |q z|) 1 (fun x _ => hq x)).trans ?_)
  rw [nsmul_eq_mul,mul_one,count_site]
  refine Nat.cast_le.mpr (card_le_card_of_injOn (fun x : B => x.val)
    (fun x hx => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2⟩) Subtype.val_injective.injOn)

omit [NeZero L] [Fintype X] in
theorem stream_price (s : X → Site L) (q₃ : Axis → X → ℝ) (R : ℝ) (B : Finset X) :
    partialMass R s q₃ B = ∑ i, lowPrice R (fourier (stream s (q₃ i) B)) := by
  simp only [partialMass,tested,scan,modeR_sq,lowPrice,fourier,stream_complex,div_eq_inv_mul]

omit [Fintype X] in
theorem stream_le (s : X → Site L) (q₃ : Axis → X → ℝ) (R : ℝ) (B : Finset X) (i : Axis) :
    lowPrice R (fourier (stream s (q₃ i) B)) ≤ partialMass R s q₃ B := by
  rw [stream_price]
  exact single_le_sum (f := fun j => lowPrice R (fourier (stream s (q₃ j) B)))
    (fun _ _ => lowPrice_nonneg _ _) (mem_univ i)

omit [Fintype X] in
theorem stream_power (ha : a ≤ L) (hR : R^2 ≤ a) (s : X → Site L)
    (q₃ : Axis → X → ℝ) (B : Finset X) (i : Axis) :
    (a:ℝ)^2 * (∑ x, (blur a (stream s (q₃ i) B) x)^2) ≤
      13 * partialMass R s q₃ B + 2197/a * ∑ x, (stream s (q₃ i) B x)^2 :=
  (blur_power ha hR _).trans (add_le_add
    (mul_le_mul_of_nonneg_left (stream_le s q₃ R B i) (by norm_num)) le_rfl)

end Mott.Spatial
