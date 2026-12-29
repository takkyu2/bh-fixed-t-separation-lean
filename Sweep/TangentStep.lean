module

public import Sweep.TangentLift

/-! # Single-slot conservation at a specified spatial vertex -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Spatial
set_option synthInstance.maxSize 512


open Sweep.Chain
variable {T a b c : ℝ}

variable {X : Type} [Fintype X] {K : Matrix X X ℝ} {U V : X → ℝ}
variable {L : ℕ} [NeZero L] {s : X → Site L} {q : Axis → X → ℝ} {u v : Site L}


def arrival (i : Axis) (u x : Site L) (a : ℝ) :=
  max a 0 * (flag (x = behind u i) - flag (x = u)) +
  min a 0 * (flag (x = u) - flag (x = ahead u i))

omit [NeZero L] in
theorem arrival_zero (i : Axis) (u x : Site L) : arrival i u x 0 = 0 := by simp [arrival]

omit [NeZero L] in
theorem test_ahead (i : Axis) (x u : Site L) :
    flag (x = behind u i) = flag (ahead x i = u) := by
  apply congrArg flag
  exact propext ⟨by rintro rfl; rw [ahead_behind],
    fun e => by rw [← e,behind_ahead]⟩

omit [NeZero L] in
theorem test_ahead_eq (i : Axis) (x u : Site L) :
    flag (ahead x i = ahead u i) = flag (x = u) := by
  rw [← test_ahead,behind_ahead]

omit [NeZero L] in
theorem edge_arrival (u : Site L) (e : Edge L) :
    ∑ i, arrival i u (src e) (Mott.step e i) = flag (dst e = u) - flag (src e = u) := by
  obtain ⟨x,j,c⟩ := e
  rw [sum_eq_single_of_mem j (mem_univ _)]
  · cases c <;> norm_num [arrival,src,dst,Mott.step,test_ahead,test_ahead_eq]
  intro i _ h
  rw [Mott.step,ite_eq_right (Ne.symm h),Int.cast_zero,arrival_zero]

omit [Fintype X] in
theorem on_arrival (hl : 3 ≤ L) (h : Cubic K s q) {x y : X} (hk : 0 < K x y)
    (u : Site L) :
    ∑ i, arrival i u (s x) (q i x) = flag (s y = u) - flag (s x = u) := by
  by_cases he : s x = s y
  · simp only [lifted_still hl h hk he,arrival_zero,sum_const_zero,he,sub_self]
  obtain ⟨e,hx,hy,_⟩ := step_toward he
  have he' : separation (s x) (s y) ≤ 1 := h.1 x y hk
  have hy' := sep_zero_iff.mp (show separation (dst e) (s y) = 0 by omega)
  simp only [lifted_edge hl h hk hx hy',← hx,← hy',edge_arrival]

end Mott.Spatial
