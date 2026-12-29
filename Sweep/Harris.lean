module

public import Sweep.Resample

/-! # The product inequality and independent fair retention -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Sweep.Bits
set_option synthInstance.maxSize 512

variable {E : Type} [DecidableEq E] {w : E → ℝ} {D A B : Finset E} {z : E}
  {f g : Finset E → ℝ}

theorem harris (hw : Valid w) (hf : Monotone f) (hg : Antitone g) (D : Finset E) :
    avg w D (fun C => g C * f C) ≤ avg w D g * avg w D f := by
  induction D using Finset.induction_on generalizing f g with
  | empty => rw [empty,empty,empty]
  | @insert z D hz ih =>
    have hm : avg w D f ≤ avg w D (fun C => f (insert z C)) :=
      avg_le hw fun _ _ => hf (subset_insert _ _)
    have hn : avg w D (fun C => g (insert z C)) ≤ avg w D g :=
      avg_le hw fun _ _ => hg (subset_insert _ _)
    rw [toss _ hz,toss _ hz,toss _ hz]
    refine (add_le_add (mul_le_mul_of_nonneg_left (ih hf hg) (sub_nonneg.mpr (hw z).2))
      (mul_le_mul_of_nonneg_left (ih (fun _ _ h => hf (insert_subset_insert z h))
        (fun _ _ h => hg (insert_subset_insert z h))) (hw z).1)).trans ?_
    have ht := mul_nonneg (mul_nonneg (hw z).1 (sub_nonneg.mpr (hw z).2))
      (mul_nonneg (sub_nonneg.mpr hm) (sub_nonneg.mpr hn))
    linarith only [ht]

def odds (w : E → ℝ) (z : E) := w z / (1 + w z)
def fair (_ : E) : ℝ := 1/2
def kept (w : E → ℝ) (z : E) := odds w z / 2

omit [DecidableEq E] in
theorem fair_valid : Valid (fair : E → ℝ) := fun _ => by norm_num [fair]

omit [DecidableEq E] in
theorem odds_valid (hw : ∀ z, 0 ≤ w z) : Valid (odds w) := by
  intro z
  have h := hw z
  unfold odds
  exact ⟨by positivity,(div_le_one (by positivity)).mpr (by linarith)⟩

omit [DecidableEq E] in
theorem kept_valid (hw : ∀ z, 0 ≤ w z) : Valid (kept w) := by
  intro z
  unfold kept
  obtain ⟨h₁,h₂⟩ := odds_valid hw z
  constructor <;> linarith

theorem retain (w : E → ℝ) (D : Finset E) (f : Finset E → ℝ) :
    avg (odds w) D (fun C => avg fair C f) = avg (kept w) D f := by
  induction D using Finset.induction_on generalizing f with
  | empty => simp only [empty]
  | @insert z D hz ih =>
    have h : avg (odds w) D (fun C => avg fair (insert z C) f) =
        avg (odds w) D (fun C => (1-fair z) * avg fair C f +
          fair z * avg fair C (fun B => f (insert z B))) := by
      exact avg_congr fun C hc => toss _ (fun he => hz (hc he)) _
    rw [toss _ hz,h,avg_add,avg_left,avg_left,ih,ih,toss (kept w) hz]
    rw [show kept w z = odds w z / 2 from rfl]
    unfold fair; ring

theorem scaled (hw : ∀ z, 0 ≤ w z) (D : Finset E) (f : Finset E → ℝ) :
    ∑ C ∈ D.powerset, (∏ z ∈ C, w z) * f C =
      (∏ z ∈ D, (1+w z)) * avg (odds w) D f := by
  induction D using Finset.induction_on generalizing f with
  | empty => simp [empty]
  | @insert z D hz ih =>
    rw [sum_powerset_insert hz,prod_insert hz,toss _ hz]
    have he : ∑ C ∈ D.powerset, (∏ e ∈ insert z C, w e) * f (insert z C) =
        w z * ∑ C ∈ D.powerset, (∏ e ∈ C, w e) * f (insert z C) := by
      rw [mul_sum]
      exact sum_congr rfl fun C hc => by
        rw [prod_insert (show z ∉ C from fun h => hz (mem_powerset.mp hc h)),mul_assoc]
    rw [he,ih,ih,show odds w z = w z / (1+w z) from rfl]
    have h := hw z
    field_simp; ring

omit [DecidableEq E] in
theorem vacant (hw : ∀ z, 0 ≤ w z) (z : E) : Real.exp (-(w z/2)) ≤ 1-kept w z := by
  have hz := hw z
  have h₁ : Real.exp (-w z) ≤ (1+w z)⁻¹ := by
    rw [Real.exp_neg]
    rw [← one_div,← one_div]
    exact one_div_le_one_div_of_le (by positivity) (by linarith [Real.add_one_le_exp (w z)])
  have h₂ : 2 * Real.exp (-(w z/2)) ≤ 1 + Real.exp (-w z) := by
    have h := sq_nonneg (1-Real.exp (-(w z/2)))
    rw [show -w z = -(w z/2) + -(w z/2) by ring,Real.exp_add]
    nlinarith only [h]
  have he : 1-kept w z = (1+(1+w z)⁻¹)/2 := by
    unfold kept odds; field_simp; ring
  rw [he]
  linarith

end Sweep.Bits
