module

public import Sweep.SpaceVisit
public import Sweep.SpaceChain

/-! # Every intermediate distance is attained above the Green threshold -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Sweep.Chain
set_option synthInstance.maxSize 512

variable {X : Type} [Fintype X] {K A : Matrix X X ℝ}
  {x y : X} {u v : X → ℝ} {n m j : ℕ}

variable {L Q : ℕ} [NeZero L] {s : X → Site L} {b : Site L → X}

open Current
open Mott (separation sep_triangle sep_symm sep_self)
variable {R D : ℕ} {Y : Type} [Fintype Y] {p : Y → X} {a : Site L}

def UnitRange (K : Matrix X X ℝ) (s : X → Site L) :=
  ∀ x y, 0 < K x y → separation (s x) (s y) ≤ 1

omit [NeZero L] [Fintype X] in
theorem UnitRange.flip (h : UnitRange K s) : UnitRange Kᵀ s := by
  intro x y he
  rw [show separation (s x) (s y) = separation (s y) (s x) from sep_symm _ _]
  exact h y x he

variable [DecidableEq X]

omit [NeZero L] [Fintype X] in
theorem UnitRange.lazy (h : UnitRange K s) : UnitRange (slow K) s := by
  intro x y he
  by_cases hh : x = y
  · subst y
    exact (Mott.sep_self _).trans_le (Nat.zero_le _)
  simp only [slow,Matrix.smul_apply,smul_eq_mul,Matrix.add_apply,Matrix.one_apply,ite_eq_right hh,zero_add] at he
  exact h x y (by linarith only [he])

theorem Markov.uphill (hk : Markov K) (hxy : x ≠ y) (hp : 0 < cone K n y x) :
    ∃ z, 0 < K x z ∧ cone K n y x < cone K n y z := by
  have ht := cone_identity K n y x
  rw [Matrix.one_apply,ite_eq_right hxy,mul_zero,zero_sub] at ht
  have hv : 0 < visits K n x y :=
    pos_of_mul_pos_right (hp.trans_le (hk.cone_bounds n y x).2) (Nat.cast_nonneg n)
  by_contra! hn
  have hu : (K *ᵥ cone K n y) x ≤ ∑ z, K x z * cone K n y x := by
    refine sum_le_sum fun z _ => ?_
    change K x z * cone K n y z ≤ K x z * cone K n y x
    rcases (hk.1 x z).eq_or_lt with he|he
    · rw [← he,zero_mul,zero_mul]
    exact mul_le_mul_of_nonneg_left (hn z he) he.le
  rw [← sum_mul,hk.2.1,one_mul] at hu
  linarith only [ht,hu,hv]

omit [NeZero L] in
theorem Markov.level (hk : Markov K) (hs : UnitRange K s)
    (hp : 0 < cone K n y x) (hr : R ≤ separation (s y) (s x)) :
    ∃ z, separation (s y) (s z) = R ∧ cone K n y x ≤ cone K n y z := by
  let T := univ.filter fun z => R ≤ separation (s y) (s z)
  have hx : x ∈ T := mem_filter.mpr ⟨mem_univ _,hr⟩
  obtain ⟨z,hz,hm⟩ := exists_max_image T (cone K n y) ⟨x,hx⟩
  refine ⟨z,?_,hm _ hx⟩
  rcases (mem_filter.mp hz).2.eq_or_lt with e|e
  · exact e.symm
  have hzy : z ≠ y := by
    rintro rfl
    rw [show separation (s z) (s z) = 0 from Mott.sep_self _] at e
    omega
  obtain ⟨w,hw,hu⟩ := hk.uphill hzy (hp.trans_le (hm _ hx))
  have he : separation (s y) (s z) ≤ separation (s y) (s w)+1 := by
    have hh : separation (s w) (s z) = separation (s z) (s w) := sep_symm _ _
    exact (sep_triangle _ (s w) _).trans (Nat.add_le_add_left (hh.trans_le (hs z w hw)) _)
  exact False.elim (hu.not_ge (hm w (mem_filter.mpr ⟨mem_univ _,by omega⟩)))

end Sweep.Chain
