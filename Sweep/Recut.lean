module

public import Mott.Conditional

/-! # Changing the initial time layer of a canonical closed film -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott
set_option synthInstance.maxSize 512


namespace Recut
variable {S A : Type} [Fintype S] [DecidableEq S] {K n m p L : ℕ}
  {B : Matrix S S ℝ} {h t w r : ℝ}
variable (l : Fin (m+1))

def move (A : Type) : Perm (Fin (m+1) → A) where
  toFun f j := f (j+l)
  invFun f j := f (j-l)
  left_inv f := by funext j; simp
  right_inv f := by funext j; simp

theorem back (f : Fin (m+1) → A) : move (-l) _ (move l _ f) = f := by
  funext j
  change f (j + -l + l) = f j
  rw [add_assoc,neg_add_cancel,add_zero]

theorem shifted (z : Film S K n m) (hz : Closed z) : Closed (move l _ z) := by
  have h₀ (j : Fin (m+1)) := hz.next (j+l,Fin.last n)
  simp only [tick_edge] at h₀
  refine ⟨⟨fun j => ?_,fun j => hz.1.2 _⟩,?_⟩
  · have he : finRotate _ (j.castSucc+l) = j.succ+l := by
      rw [finRotate_apply,add_right_comm,← finRotate_apply,rotate_mid]
    have hh := h₀ j.castSucc
    rw [he] at hh
    exact hh
  have he : finRotate _ (Fin.last m+l) = 0+l := by
    rw [finRotate_apply,add_right_comm,← finRotate_apply,finRotate_last]
  have hh := h₀ (Fin.last m)
  rw [he] at hh
  exact hh

theorem value (z : Film S K n m) (hw : canonW p B h t z ≠ 0) :
    canonW p B h t (move l _ z) = canonW p B h t z := by
  obtain ⟨hi,hz⟩ := canon_of_ne hw
  rw [canonW,canonW,ite_eq_left hi,ite_eq_left (show ∑ x, initial (move l _ z) x = p from hz.pop hi (0+l,0)),
    closedW_eq hz,closedW_eq (shifted l z hz)]
  exact Equiv.prod_comp (Equiv.addRight l) (fun j => ∏ i, drawWeight B h t (z j i))

theorem invariant (p : ℕ) (B : Matrix S S ℝ) (h t : ℝ) (z : Film S K n m) :
    canonW p B h t (move l _ z) = canonW p B h t z := by
  by_cases he : canonW p B h t z = 0
  · by_cases ht : canonW p B h t (move l _ z) = 0
    · rw [ht,he]
    simpa only [back] using (value (-l) _ ht).symm
  exact value l _ he

theorem spool_move (hp : p ≤ K) (z : Film S K n m) (F : Reel p n m → ℝ) :
    (spool hp (move l _ z)).eval F =
      (spool hp z).eval (fun π => F (move l _ π)) := by
  simp only [Weighted.eval,spool]
  rw [← Equiv.sum_comp (move l (Fin (n+1) → Wiring p))]
  refine sum_congr rfl fun π _ => ?_
  exact congrArg (· * F (move l _ π)) (Equiv.prod_comp (Equiv.addRight l)
    (fun j => ∏ i, routing hp (z j i) (π j i)))

omit [DecidableEq S] [Fintype S] in
theorem sample (hp : p ≤ K)
    (P : MeshLaw p ((n+1)*(m+1)) (cubicRates L r) h (w/((n+1:ℕ):ℝ)))
    (f : Tip (Site L) p → ℝ) :
    P.law.eval f = (P.histories K).eval (fun z =>
      (spool hp z).eval fun π => expandTip f (initial (move l _ z)) (turn (move l _ π))) := by
  rw [P.law_eval hp,MeshLaw.histories,Weighted.unit_eval,Weighted.unit_eval,fixed_eval,fixed_eval]
  congr 1
  rw [← Equiv.sum_comp (move l (Fin (n+1) → Draw (Site L) K))]
  refine sum_congr rfl fun z _ => ?_
  rw [invariant,spool_move]

end Recut
end Mott

