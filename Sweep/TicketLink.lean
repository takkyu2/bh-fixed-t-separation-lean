module

public import Sweep.TicketGram

/-! # The sum of the slot drifts tests the squared masses of actual cycles -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott
set_option synthInstance.maxSize 512

variable {S : Type} [Fintype S] [DecidableEq S] {p C k m : ℕ} [NeZero p]
  {A B : Weighted S} {q : Tip S p} {x y : S} {Z : ℝ}
namespace Tip

def sumLink (q : Tip S p) (C k : ℕ) (A : Weighted S) :=
  ∑ i : Fin C, ∑ j : Fin C, q.link k i j A A

def coord (q : Tip S p) (C k : ℕ) (A : Weighted S) (D : Finset (Fin p)) :=
  q.probe C A (fun i => chip q.2 k i D)

omit [DecidableEq S] in
theorem to_probe (q : Tip S p) (C k : ℕ) (A : Weighted S) :
    q.sumLink C k A =
      q.probe C A (fun a => q.probe C A (relation k q.2 a)) := by
  unfold sumLink
  conv_rhs => rw [probe]
  refine sum_congr rfl fun i _ => ?_
  unfold link
  rw [← A.eval_sum univ (fun (j : Fin C) x => A.eval (q.slotGap k i j x))]
  refine A.eval_congr fun x _ => ?_
  unfold slotGap
  by_cases h : i.val < number q.1 x
  · simp only [atRank,ite_eq_left h,probe]
  simp only [atRank,ite_eq_right h,Weighted.eval_const,zero_mul,sum_const_zero]

omit [DecidableEq S] in
theorem link_gram (q : Tip S p) (C k : ℕ) (A : Weighted S) :
    q.sumLink C k A = 2*(∑ D, q.coord C k A D ^ 2) -
      (q.probe C A (fun i => flag (Long k q.2 i)))^2 := by
  rw [to_probe]
  have hx (a : Fin p) : q.probe C A (relation k q.2 a) =
      2*(∑ D, chip q.2 k a D * q.coord C k A D) -
        flag (Long k q.2 a) * q.probe C A (fun b => flag (Long k q.2 b)) := by
    unfold relation
    simp only [← chip_gram,probe_sub,probe_mul]
    rw [probe_sum _ _ _ _ (fun D b => chip q.2 k a D * chip q.2 k b D)]
    simp only [probe_mul,coord]
  simp only [hx,probe_sub,probe_mul,probe_right]
  rw [probe_sum _ _ _ _ (fun D a => chip q.2 k a D * q.coord C k A D)]
  simp only [probe_right,sq,coord]

omit [DecidableEq S] in
theorem coord_dot (q : Tip S p) (C k : ℕ) (A : Weighted S) :
    (∑ D, q.coord C k A D * globalCoord q.2 D) =
      q.probe C A (fun i => flag (Long k q.2 i) * lengthFrac q.2 i) := by
  simp only [coord,← probe_right]
  rw [← probe_sum _ _ _ _ (fun D i => chip q.2 k i D * globalCoord q.2 D)]
  simp only [chip_dot]

end Tip
end Mott
