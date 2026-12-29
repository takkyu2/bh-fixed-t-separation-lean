module

public import Sweep.DrainGood

/-! # The contribution from one designated first arc in a mixed pair -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Wind.Resolvent
set_option synthInstance.maxSize 512

variable {α : Type} [Fintype α] {f g : Perm α} {x y z a b : α}
  {B P C : Finset α} {q d : α → ℝ}

variable {ι : Type} [Fintype ι] [DecidableEq ι] (D : Switches ι α)
  {i : ι} {c : Toss ι}


variable {d : Toss ι} {U : Finset α}

open Sweep.Chain
variable {L Q m : ℕ} [NeZero L] {s : α → Site L} {u : α → ℝ}

open Sweep.Current Sweep.Bose
variable {q₃ : Axis → α → ℝ} {R δ : ℝ} {j : Axis}

variable {ρ : ℝ} {F : ℕ}


omit [Fintype ι] in
theorem others (G : TestSet α) (hx : x ∈ P) (c : Toss ι) :
    G.mixed (D.run c) P x = G.score (D.run c) P x *
      G.weigh (arcPower ((reconnect D P x c).run c) (P.erase x)) := by
  rw [G.arc_score,TestSet.mixed,← mul_sum]
  refine congrArg (_ * ·) (sum_congr rfl fun a ha => ?_)
  exact congrArg G.mass (close_rest hx (f := D.run c) rfl ha).symm

def gross (α : Type) [Fintype α] := Fintype.card α *
  (48019 * (Fintype.card α:ℝ)^2)

theorem gross_bound (G : TestSet α) (hg : G.cap) (f : Perm α) (P : Finset α) :
    G.weigh (arcPower f P) ≤ gross α := by
  rw [G.arc_score]
  have ht (x : α) : G.score f P x ≤ 48019 * (Fintype.card α:ℝ)^2 :=
    (hg _).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (card_le_univ _)) _) (by norm_num))
  refine (sum_le_sum fun x _ => ht x).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_univ _)) (by positivity)

def excessPrice (s : α → Site L) (Q m F : ℕ) (P : Finset α) (c : Toss ι) :=
  Fintype.card α * (48019 * (m:ℝ)) + gross α * flag (¬ openings D s Q m F P c)

theorem pair_toll (hf : Embedded D s q₃) (hl : 8*m+3 ≤ L)
    (hs : Crowded s Q) (hQ : 1 ≤ Q) (hx : x ∈ P) (c : Toss ι)
    (hρ : (F:ℝ)*Q ≤ ρ*(L:ℝ)^3) (hp : 0 ≤ ρ)
    (j : Axis) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) (R : ℝ) :
    let G := quartModes s q₃ R j hδ
    G.mixed (D.run c) P x ≤
      2 * (G.score (D.run c) P x *
        G.weigh (fun p => afterCharge D P x c (centerAfter s Q m P x p))) +
      G.score (D.run c) P x *
        (2*ρ*fixedPrice D G P x c L Q m R + excessPrice D s Q m F P c) := by
  intro G
  rw [others D G hx,mul_left_comm (2:ℝ),← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (G.score_pos _ _ _)
  by_cases h : openings D s Q m F P c
  · rw [excessPrice,flag_zero (not_not.mpr h),mul_zero,add_zero,← add_assoc]
    exact center_price D hf hl hs hQ hx h hρ hp j hδ hδ' R
  have ht : 0 ≤ G.weigh (fun p => afterCharge D P x c (centerAfter s Q m P x p)) :=
    G.pos fun _ => sum_nonneg fun _ _ => sq_nonneg _
  have hw := fixedPrice_pos D G P x c L Q m R
  rw [excessPrice,flag_one h,mul_one]
  exact (gross_bound G (TestSet.cap_modes s (fun i z => (hf.2 i c z).1) R j hδ hδ') _ _).trans
    ((le_add_of_nonneg_left (by positivity)).trans ((le_add_of_nonneg_left
      (mul_nonneg (by positivity) hw)).trans (le_add_of_nonneg_left (by positivity))))

end Mott.Wind.Resolvent
