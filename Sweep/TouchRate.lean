module

public import Sweep.TouchFactor

/-! # Internal contacts and the normalization by total cross-arc contacts -/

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

variable {κ : ℝ}

open Spray
variable (S : Spray α) {J N t k n : ℕ} {r η : ℝ}

open TestSet




def selfTouch (P : Finset α) (c : Toss ι) (x : α) :=
  bridges D (shard (D.run c) P x) (shard (D.run c) P x)

omit [Fintype ι] in
theorem touch_line_sum (hb : D.Built) (hx : x ∈ P) (c : Toss ι) :
    (∑ y ∈ P, touchTable D P c x y) + selfTouch D P c x =
      bridges D (mesh (D.run c) P) (shard (D.run c) P x) := by
  rw [bridges_swap D hb,← span_all,span_bridges,← sum_erase_add _ _ hx,
    touchTable,ite_eq_left rfl,add_zero]
  conv_rhs => rw [← sum_erase_add _ _ hx]
  refine congrArg (· + selfTouch D P c x) (sum_congr rfl fun y hy => ?_)
  rw [touchTable,ite_eq_right (mem_erase.mp hy).1]

omit [Fintype ι] in
theorem touch_balance (hb : D.Built) (P : Finset α) (c : Toss ι) :
    touchMass D P c + (∑ x ∈ P, selfTouch D P c x) =
      bridges D (mesh (D.run c) P) (mesh (D.run c) P) := by
  rw [touchMass,touchSum,← sum_add_distrib,
    sum_congr rfl (fun x hx => touch_line_sum D hb hx c),← span_bridges,span_all]

omit [Fintype ι] in
theorem touchMass_le (hb : D.Built) (P : Finset α) (c : Toss ι) :
    touchMass D P c ≤ (#(mesh (D.run c) P):ℝ) :=
  (le_add_of_nonneg_right (sum_nonneg (s := P) (fun x _ =>
    show 0 ≤ selfTouch D P c x from bridges_nonneg D _ _))).trans
    ((touch_balance D hb P c).trans_le (bridges_le D _ _))

omit [Fintype ι] in
theorem touchMass_pos (P : Finset α) (c : Toss ι) : 0 ≤ touchMass D P c :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => table_nonneg D _ _ _ _

omit [Fintype ι] in
theorem touchDensity_pos (P : Finset α) (c : Toss ι) : 0 ≤ touchDensity D P c :=
  div_nonneg (touchMass_pos D P c) (sq_nonneg _)

omit [Fintype ι] in
theorem touchDensity_le (hb : D.Built) (P : Finset α) (c : Toss ι) :
    touchDensity D P c * #(mesh (D.run c) P) ≤ 1 := by
  let v : ℝ := #(mesh (D.run c) P)
  rcases (Nat.cast_nonneg _ : 0 ≤ v).eq_or_lt with hh|hh
  · change touchDensity D P c * v ≤ 1
    rw [show v = 0 from hh.symm,mul_zero]; norm_num
  change touchMass D P c / v^2 * v ≤ 1
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity),one_mul,sq]
  exact mul_le_mul_of_nonneg_right (touchMass_le D hb P c) hh.le

end Mott.Wind.Resolvent
