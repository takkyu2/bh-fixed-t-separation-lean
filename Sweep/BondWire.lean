module

public import Sweep.Missed
public import Sweep.PowerCost

/-! # Exponential cost of each individual winding, keeping the two-hop decisions -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott.Book
set_option synthInstance.maxSize 512


open Sweep Short
open scoped Fin.CommRing
variable {τ : Type} {L K n m p d : ℕ} [NeZero K] (B : Book τ L K n m p d)
  {s : Port p n m} {x y : Site L} {t : Stamp n m} {i : B.Mark}
  {π : Reel p n m} {c : Toss B.Mark}


open Wind
variable [NeZero L] [Fintype τ] [NeZero p]

def reachCost (c : Toss B.Mark) (R : ℕ) (x : Site L) :=
  Geo.marker (Geo.hood L) space (fun z => 0*(excess z:ℝ)) x R B.debris (B.bonds c)

def fall (R L : ℕ) := Real.exp (-(Geo.toll R/14)*(L:ℝ))

theorem fall_pos (R L : ℕ) : 0 < fall R L := Real.exp_pos _

theorem pair_ineq {a b D E : ℝ} (ha : a^4 ≤ D) (hb : Real.exp (2*b) ≤ E) :
    a^2 ≤ Real.exp (-b) * (D + E) := by
  rw [Real.exp_neg,← div_eq_inv_mul,le_div_iff₀ (Real.exp_pos _)]
  rw [two_mul,Real.exp_add] at hb
  nlinarith only [sq_nonneg (a^2-Real.exp b),sq_nonneg (a^2+Real.exp b),ha,hb]

theorem circuit_bound (ha : B.Aligned π) (c : Toss B.Mark) (R : ℕ) (i : Axis)
    {A : Finset (Port p n m)} (hA : A ∈ loops (dial (B.contacts.replace c π))) :
    Wind.cost (filmD B.slots (seam i) B.z) A ≤
      fall R L * (powerCost B.z + ∑ x, B.reachCost c R x) := by
  let d := ∑ a ∈ A, filmD B.slots (seam i) B.z a
  have he := B.contacts.change_follows c ha.follows
  have hp (x) : 0 ≤ B.reachCost c R x := (Real.exp_pos _).le
  obtain ⟨x,hx⟩ := B.loop_near ha c hA
  change d^2 ≤ _
  by_cases hn : d = 0
  · rw [hn,zero_pow (by decide : 2 ≠ 0)]
    exact mul_nonneg (fall_pos _ _).le (add_nonneg (powerCost_pos _)
      (sum_nonneg fun u _ => hp u))
  have hL : (L:ℝ) ≤ (B.district c x).card * (7:ℝ) := by
    have hh : L ≤ ((cubicGraph L).near (B.district c x)).card :=
      le_of_not_gt fun ht => hn (no_seam B.chart B.large B.routed he i hA hx ht)
    exact_mod_cast hh.trans ((cubicGraph L).near_card cubicGraph_card _)
  rw [fall,neg_mul]
  apply pair_ineq
  · obtain ⟨a,rfl⟩ := has_root hA
    have hh := winding_load B.chart B.large B.routed he i a
    rcases hh with h|⟨_,h⟩
    · exact (hn h).elim
    rw [← show |d|^4 = d^4 by rw [show (4:ℕ) = 2*2 by rfl,pow_mul,sq_abs,pow_mul]]
    exact (pow_le_pow_left₀ (abs_nonneg _) h _).trans (work_four B.packed _)
  refine le_trans ?_ (single_le_sum (s := univ) (f := B.reachCost c R)
    (fun u _ => hp u) (mem_univ x))
  simp only [reachCost,Geo.marker,zero_mul,sum_const_zero,add_zero]
  refine Real.exp_le_exp.mpr ?_
  change _ ≤ Geo.toll R * (B.district c x).card
  linarith only [mul_le_mul_of_nonneg_left hL (Geo.toll_pos R).le]

theorem aligned_cost (ha : B.Aligned π) (c : Toss B.Mark) (R : ℕ) (i : Axis) :
    self (filmD B.slots (seam i) B.z) (dial (B.contacts.replace c π)) ≤
      p * fall R L * (powerCost B.z + ∑ x, B.reachCost c R x) := by
  unfold self
  refine le_trans (sum_le_sum fun _ h => B.circuit_bound ha c R i h) ?_
  rw [sum_const,nsmul_eq_mul,mul_assoc (p:ℝ)]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (loops_card _))
    (mul_nonneg (fall_pos _ _).le (add_nonneg (powerCost_pos _)
      (sum_nonneg fun _ _ => (Real.exp_pos _).le)))

variable [DecidableEq τ]

theorem spool_cost (R : ℕ) (i : Axis) :
    (spool B.slots B.z).positive.eval (fun π =>
      self (filmD B.slots (seam i) B.z) (dial π)) ≤
      p * fall R L * (powerCost B.z + ∑ x, Neutral.weigh (Geo.hood L) space
        (fun y => 0*(excess y:ℝ)) x R (pool B.cal B.two n L) B.bag) := by
  rw [Weighted.positive_eval,← B.align_law,← Weighted.positive_eval]
  refine Weighted.eval_upper _ (by rw [Weighted.positive_total,spool_total]) ?_
  intro π hπ
  have ht := B.aligned (B.chart.follows_of_ne (mem_filter.mp hπ).2)
  refine le_trans ((fair B.Mark).law.eval_mono (fun c _ => B.aligned_cost ht c R i)) ?_
  rw [Weighted.eval_mul,Weighted.eval_add,Weighted.eval_const,Coins.total,mul_one,
    Weighted.eval_sum _ _ (fun x c => B.reachCost c R x)]
  simp only [reachCost,B.marker_eq,le_refl]

end Mott.Book
