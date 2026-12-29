module

public import Sweep.HopMoment
public import Sweep.Identities

/-! # Winding cost per true hop on a tagged orbit -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep

variable {L n : ℕ} {v g : ℝ}

namespace Kernel


variable {i : Axis} {h : History L n} {A : Finset (Label L)} {d : ℝ}

def tagBill (v g : ℝ) (h : History L n) :=
  ∑ j, marked v g j h

theorem bill_pos (v g : ℝ) (h : History L n) : 0 ≤ tagBill v g h :=
  sum_nonneg fun _ _ => (Real.exp_pos _).le

theorem price_pos (hv : 0 < v) (hg : 0 ≤ g) : 0 < price v g := by
  unfold price amplified
  positivity

theorem hop_bound (hv : 0 ≤ v) (hg : 0 ≤ g) (hh : mass v g h ≠ 0) (i : Axis)
    (ha : A ∈ cycles h.1) :
    (L:ℝ)*|(WC h.2.2 i A:ℝ)| ≤ activity A h.2.2 := by
  have he := congrArg (fun z : ℤ => |(z:ℝ)|) (lifted hv hg h hh i A ha)
  simp only [Int.cast_mul,Int.cast_natCast,abs_mul,Nat.abs_cast] at he
  rw [← he,displacement,sum_comm,Int.cast_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
  cases h.2.2 j with
  | none => simp [visit]
  | some p =>
    by_cases hp : p.2 ∈ A <;> simp [hp,visit,signStep]
    split_ifs <;> norm_num

theorem one_turn {z : ℤ} (hz : z ≠ 0) : 1 ≤ |(z:ℝ)| := by
  exact_mod_cast Int.one_le_abs hz

theorem excess_tag (hl : 0 < L) (hv : 0 ≤ v) (hg : 0 ≤ g)
    (hh : mass v g h ≠ 0) (ha : A ∈ cycles h.1)
    (he : price v g * A.card < (L:ℝ)*|(WC h.2.2 i A:ℝ)|) :
    1 ≤ (WC h.2.2 i A:ℝ)^2 ∧
    (WC h.2.2 i A:ℝ)^2 ≤ 2 * Real.exp (-(L:ℝ)) * tagBill v g h := by
  have hd : 0 ≤ price v g := by unfold price amplified; positivity
  have ht := hop_bound hv hg hh i ha
  have hw : WC h.2.2 i A ≠ 0 := by
    intro hw
    simp [hw] at he
    exact (not_lt.mpr (by positivity)) he
  have hn := one_turn hw
  have ha' : (L:ℝ) ≤ activity A h.2.2 :=
    (le_mul_of_one_le_right (by positivity) hn).trans ht
  have hb : |(WC h.2.2 i A:ℝ)| ≤ activity A h.2.2 :=
    (le_mul_of_one_le_left (abs_nonneg _) (by exact_mod_cast hl)).trans ht
  rw [← sq_abs]
  refine ⟨one_le_pow₀ hn, (pow_le_pow_left₀ (abs_nonneg _) hb _).trans ?_⟩
  have hx := Real.pow_div_factorial_le_exp _ (le_trans (by positivity) ha') 2
  norm_num [Nat.factorial] at hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp ha
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (single_le_sum (f := fun j => marked v g j h) (fun _ _ => (Real.exp_pos _).le) hj)
    (by positivity))
  rw [marked,mul_assoc,← Real.exp_add]
  apply le_trans (b := 2 * Real.exp (activity (orbit h.1 j) h.2.2))
  · linarith only [hx]
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by norm_num)
  linarith only [ha',he,ht]

end Kernel
end Sweep
