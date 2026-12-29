module

public import Sweep.ReserveMix

/-! # Variance of weighted spatial sums under a two-point mixing estimate -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Spatial
set_option synthInstance.maxSize 512

open Patch Catalogue Tags
variable {L R : ℕ} [NeZero L] {X : Type} {W : Weighted X}
  {f g : X → ℝ} {ε : ℝ} {U : Site L → X → ℝ}

def correlate (W : Weighted X) (f g : X → ℝ) :=
  W.eval (fun z => f z * g z) - W.eval f * W.eval g

theorem correlate_eq (hw : W.total = 1) (f g : X → ℝ) :
    W.eval (fun z => (f z - W.eval f) * (g z - W.eval g)) = correlate W f g := by
  simp only [sub_mul,mul_sub,Weighted.eval_sub,Weighted.eval_right,Weighted.eval_mul,
    Weighted.eval_const,hw,mul_one,correlate]
  ring

theorem correlate_le (hw : W.total = 1)
    (hf : ∀ z ∈ W.dom, f z ∈ Set.Icc (0:ℝ) 1)
    (hg : ∀ z ∈ W.dom, g z ∈ Set.Icc (0:ℝ) 1) : |correlate W f g| ≤ 1 := by
  have hf' : W.eval f ∈ Set.Icc (0:ℝ) 1 :=
    ⟨W.eval_nonneg fun z hz => (hf z hz).1,W.eval_upper hw fun z hz => (hf z hz).2⟩
  have hg' : W.eval g ∈ Set.Icc (0:ℝ) 1 :=
    ⟨W.eval_nonneg fun z hz => (hg z hz).1,W.eval_upper hw fun z hz => (hg z hz).2⟩
  have hi : W.eval (fun z => f z * g z) ∈ Set.Icc (0:ℝ) 1 :=
    ⟨W.eval_nonneg fun z hz => mul_nonneg (hf z hz).1 (hg z hz).1,W.eval_upper hw
      fun z hz => (mul_le_of_le_one_right (hf z hz).1 (hg z hz).2).trans (hf z hz).2⟩
  rw [correlate,abs_le]
  constructor <;> linarith only [hi.1,hi.2,mul_nonneg hf'.1 hg'.1,
    (mul_le_of_le_one_right hf'.1 hg'.2).trans hf'.2]

def blockSum (W : Weighted X) (U : Site L → X → ℝ) (A : Finset (Site L))
    (b : Site L → ℝ) (z : X) := ∑ x ∈ A, b x * (U x z - W.eval (U x))

omit [NeZero L] in
theorem block_identity (hw : W.total = 1) (U : Site L → X → ℝ) (A : Finset (Site L))
    (b : Site L → ℝ) :
    W.eval (fun z => blockSum W U A b z ^ 2) =
      ∑ x ∈ A, ∑ y ∈ A, b x * b y * correlate W (U x) (U y) := by
  simp only [blockSum,sq,sum_mul,mul_sum,Weighted.eval_sum]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [← correlate_eq hw,← Weighted.eval_mul]
  exact W.eval_congr fun z _ => by ring

theorem block_sum (hw : W.total = 1) (hL : width R ≤ L) (he : 0 ≤ ε)
    (hu : ∀ x z, z ∈ W.dom → U x z ∈ Set.Icc (0:ℝ) 1)
    (hc : ∀ x y, R < separation x y → |correlate W (U x) (U y)| ≤ ε)
    (A : Finset (Site L)) {b : Site L → ℝ} (hb : ∀ x, |b x| ≤ 1) :
    W.eval (fun z => blockSum W U A b z ^ 2) ≤
      #A * ((width R:ℝ)^3 + #A * ε) := by
  rw [block_identity hw]
  refine (sum_le_card_nsmul _ _ ((width R:ℝ)^3 + #A * ε) ?_).trans_eq (by rw [nsmul_eq_mul])
  intro x _
  have hi (y : Site L) : b x * b y * correlate W (U x) (U y) ≤
      flag (separation x y ≤ R) + ε := by
    apply le_trans (le_abs_self _)
    rw [abs_mul,abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) ((mul_le_of_le_one_left
      (abs_nonneg _) (hb x)).trans (hb y))).trans ?_
    by_cases hh : separation x y ≤ R
    · rw [flag_one hh]
      exact (correlate_le hw (hu x) (hu y)).trans (le_add_of_nonneg_right he)
    rw [flag_zero hh,zero_add]
    exact hc _ _ (lt_of_not_ge hh)
  refine (sum_le_sum fun y _ => hi y).trans ?_
  rw [sum_add_distrib,sum_const,nsmul_eq_mul]
  exact add_le_add ((sum_le_sum_of_subset_of_nonneg (subset_univ _)
    (fun _ _ _ => flag_nonneg _)).trans (ball_sum hL x)) le_rfl

end Mott.Spatial
