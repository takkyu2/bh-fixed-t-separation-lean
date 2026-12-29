module

public import Sweep.ContactTurn

/-! # Contact with the two arcs as a product of physical rank observables -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott
set_option synthInstance.maxSize 512



variable {S : Type} [Fintype S] [DecidableEq S] {p J T : ℕ}
  {B : Matrix S S ℝ} {h t : ℝ}
variable [NeZero p] {ι : Type} [Fintype ι] {F : ι → Ticket S}
  {n a c : ℕ} {H δ r : ℝ} {D : Ticket S}


variable {P : Finset (Fin p)} {x y : Fin p} {N G : Wiring p → ℝ}
  {q : Tip S p} {u : Occ S p} {i j C k m : ℕ}
open Marks


namespace Tip

def sample (q : Tip S p) (P : Finset (Fin p)) (x : Fin p) (n i : ℕ) (z : S) :=
  q.atRank i z (hit P x n q.2)

def contact (q : Tip S p) (P : Finset (Fin p)) (x y : Fin p) (n i j : ℕ)
    (G : Wiring p → ℝ) (z w : S) :=
  (q.sample P x n i z * q.sample P y n j w +
    q.sample P y n i z * q.sample P x n j w) * G q.2

omit [DecidableEq S] in
theorem sample_unit (q : Tip S p) (P : Finset (Fin p)) (x : Fin p) (n i : ℕ) (z : S) :
    q.sample P x n i z ∈ Set.Icc (0:ℝ) 1 := by
  unfold sample atRank
  split
  · exact flag_unit _
  exact ⟨le_rfl,zero_le_one⟩

omit [DecidableEq S] in
theorem contact_bound (ht : Test P x y N G) (q : Tip S p) (n i j : ℕ) (z w : S) :
    |q.contact P x y n i j G z w| ≤ 2 := by
  have hu (x y) : |q.sample P x n i z * q.sample P y n j w| ≤ 1 := by
    have hx := q.sample_unit P x n i z
    have hy := q.sample_unit P y n j w
    rw [abs_of_nonneg (mul_nonneg hx.1 hy.1)]
    exact (mul_le_of_le_one_right hx.1 hy.2).trans hx.2
  rw [contact,abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (ht.bound _)).trans
    ((abs_add_le _ _).trans ((add_le_add (hu x y) (hu y x)).trans_eq (by norm_num)))

end Tip
namespace Ticket

omit [DecidableEq S] in
theorem contact_exact (ht : Test P x y N G) (ha : D.Active q.1) (n : ℕ) :
    q.contact P x y n D.lo D.hi G D.left D.right = D.joint P x y n N q := by
  rw [joint,watch_iff ha,watch_iff ha,two_orientations (separate ht.first ht.second ht.ne),
    Tip.contact]
  simp only [Tip.sample,Tip.atRank,ite_eq_left ha.1,ite_eq_left ha.2.1]
  rw [add_mul,add_mul,change]
  congr 1
  · exact (oriented ht (active_turn ha) n).symm
  rw [mul_comm (hit P y _ _ _),mul_comm (flag _)]
  exact (oriented ht (active_turn ha).swap n).symm

omit [DecidableEq S] in
theorem contact_residual (ht : Test P x y N G) (D : Ticket S) (q : Tip S p) (n : ℕ) :
    |q.contact P x y n D.lo D.hi G D.left D.right - D.joint P x y n N q| ≤
      2 * flag (D.left = D.right) := by
  by_cases ha : D.Active q.1
  · rw [contact_exact ht ha,sub_self,abs_zero]
    exact mul_nonneg zero_le_two (flag_nonneg _)
  have hz : D.joint P x y n N q = 0 := by simp [joint,change,act,op,ha]
  rw [hz,sub_zero]
  by_cases he : D.left = D.right
  · rw [flag_one he,mul_one]; exact Tip.contact_bound ht _ _ _ _ _ _
  by_cases hl : D.lo < number q.1 D.left
  · have hr : ¬D.hi < number q.1 D.right := fun h => ha ⟨hl,h,he⟩
    simp [Tip.contact,Tip.sample,Tip.atRank,hr,flag,he]
  simp [Tip.contact,Tip.sample,Tip.atRank,hl,flag,he]

end Ticket

end Mott
