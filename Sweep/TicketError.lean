module

public import Sweep.TicketSway

/-! # Errors of the split-merge identity for two prescribed slots -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott
set_option synthInstance.maxSize 512

variable {S : Type} [Fintype S] [DecidableEq S] {p J T : ℕ}
  {B : Matrix S S ℝ} {h t : ℝ}
variable [NeZero p] {ι : Type} [Fintype ι] {F : ι → Ticket S} {W : ι → Tip S p → ℝ}
  {k m a c : ℕ} {K H δ r : ℝ} {D : Ticket S}

variable {q : Tip S p} {x y : S}

namespace Tip

def census (q : Tip S p) (k : ℕ) (x : S) := Marked.count k x (place q.1) q.2
def rim (q : Tip S p) (k m : ℕ) (x : S) := q.census m x - q.census k x

def atRank (q : Tip S p) (j : ℕ) (x : S) (f : Fin p → ℝ) :=
  if j < number q.1 x then f (slotAt q.1 x j) else 0

def slotGap (q : Tip S p) (k i j : ℕ) (x y : S) :=
  q.atRank i x (fun a => q.atRank j y (relation k q.2 a))

def fast (q : Tip S p) (k i j : ℕ) (x y : S) :=
  flag (i < number q.1 x ∧ j < number q.1 y ∧
    (x = y ∨ Short q.2 k (slotAt q.1 x i) (slotAt q.1 y j)))

omit [NeZero p] in
theorem census_mono (q : Tip S p) (hm : m ≤ k) (x : S) : q.census k x ≤ q.census m x := by
  unfold census Marked.count
  refine sum_le_sum fun i _ => ?_
  split
  · exact flag_mono fun he => long_mono he hm
  exact le_rfl

omit [NeZero p] in
theorem census_nonneg (q : Tip S p) (k : ℕ) (x : S) : 0 ≤ q.census k x := by
  unfold census Marked.count
  exact sum_nonneg fun _ _ => by split <;> first | apply flag_nonneg | exact le_rfl

omit [NeZero p] in
theorem rim_nonneg (q : Tip S p) (hm : m ≤ k) (x : S) : 0 ≤ q.rim k m x :=
  sub_nonneg.mpr (q.census_mono hm x)

omit [NeZero p] in
theorem rim_pays (q : Tip S p) (hm : 2*m ≤ k) {i : Fin p} (hi : place q.1 i = x) :
    flag (Border k q.2 i) ≤ q.rim k m x := by
  unfold rim census Marked.count
  rw [← sum_sub_distrib]
  have hn (a : Fin p) : 0 ≤
      (if place q.1 a = x then flag (Long m q.2 a) else 0) -
      (if place q.1 a = x then flag (Long k q.2 a) else 0) := by
    split
    · exact sub_nonneg.mpr (flag_mono fun he => long_mono he (by omega))
    exact sub_nonneg.mpr le_rfl
  refine le_trans ?_ (single_le_sum (fun a _ => hn a) (mem_univ i))
  by_cases hb : Border k q.2 i
  · have h₁ : Long m q.2 i := by unfold Border at hb; unfold Long; omega
    have h₂ : ¬Long k q.2 i := not_lt.mpr hb.1
    rw [flag_one hb,ite_eq_left hi,ite_eq_left hi,flag_one h₁,flag_zero h₂,sub_zero]
  rw [flag_zero hb]
  exact hn i

end Tip

theorem Ticket.slot_error (D : Ticket S) (hm : 2*m ≤ k) (q : Tip S p) :
    |q.slotGap k D.lo D.hi D.left D.right - D.delta k q| ≤
      2*(q.rim k m D.left + q.rim k m D.right +
        q.fast k D.lo D.hi D.left D.right + q.fast k D.hi D.lo D.right D.left) := by
  have hu := q.rim_nonneg (show m ≤ k by omega)
  have hz (i j x y) : 0 ≤ q.fast k i j x y := flag_nonneg _
  by_cases he : D.lo < number q.1 D.left ∧ D.hi < number q.1 D.right
  · rw [Tip.slotGap,Tip.atRank,ite_eq_left he.1,Tip.atRank,ite_eq_left he.2]
    by_cases hx : D.left = D.right
    · have ha : ¬D.Active q.1 := fun h => h.2.2 hx
      have hf : q.fast k D.lo D.hi D.left D.right = 1 := flag_one ⟨he.1,he.2,.inl hx⟩
      rw [delta_zero ha,sub_zero,hf]
      exact (relation_range _ _ _ _).trans (by linarith only [hu D.left,hu D.right,hz D.hi D.lo D.right D.left])
    rw [abs_sub_comm,delta,act,op,ite_eq_left (show D.Active q.1 from ⟨he.1,he.2,hx⟩)]
    refine (relation_error k q.2 (slotAt q.1 D.left D.lo) (slotAt q.1 D.right D.hi)).trans ?_
    exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add
      (add_le_add (q.rim_pays hm (place_slotAt he.1)) (q.rim_pays hm (place_slotAt he.2)))
      (flag_mono fun h => ⟨he.1,he.2,.inr h⟩)) (flag_mono fun h => ⟨he.2,he.1,.inr h⟩)) zero_le_two
  have h0 : q.slotGap k D.lo D.hi D.left D.right = 0 := by
    simp only [Tip.slotGap,Tip.atRank]
    split_ifs <;> tauto
  rw [h0,delta_zero (fun h => he ⟨h.1,h.2.1⟩),sub_self,abs_zero]
  exact mul_nonneg zero_le_two (add_nonneg (add_nonneg
    (add_nonneg (hu _) (hu _)) (hz _ _ _ _)) (hz _ _ _ _))

end Mott
