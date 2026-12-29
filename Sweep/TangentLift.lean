module

public import Sweep.TangentRow

/-! # Identifying the signed nearest-neighbor step from its coordinate lift -/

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


omit [NeZero L] in
theorem lifted_unique (hl : 3 ≤ L) {x y : ℝ} (hx : |a| ≤ 1) (hy : |b| ≤ 1)
    (ha : ∃ i : ℤ, a = y-x + L*(i:ℝ)) (hb : ∃ i : ℤ, b = y-x + L*(i:ℝ)) : a = b := by
  obtain ⟨i,hi⟩ := ha
  obtain ⟨j,hj⟩ := hb
  have he : a - b = L * ((i-j:ℤ):ℝ) := by push_cast; rw [hi,hj]; ring
  by_cases h : i=j
  · rw [h] at hi
    exact hi.trans hj.symm
  have h₁ : (1:ℝ) ≤ |((i-j:ℤ):ℝ)| := by
    exact_mod_cast (show (1:ℤ) ≤ |i-j| by have := abs_pos.mpr (sub_ne_zero.mpr h); omega)
  have h₂ : (3:ℝ) ≤ |a-b| := by
    rw [he,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) L)]
    exact (show (3:ℝ) ≤ L by exact_mod_cast hl).trans (le_mul_of_one_le_right
      (Nat.cast_nonneg _) h₁)
  linarith only [h₂,abs_sub a b,hx,hy]

omit [Fintype X] [NeZero L] in
theorem lifted_still (hl : 3 ≤ L) (h : Cubic K s q) {x y : X} (hk : 0 < K x y)
    (he : s x = s y) (i : Axis) : q i x = 0 := by
  obtain ⟨ha,hb⟩ := h.2 i x y hk
  refine lifted_unique hl ha (by simp) hb ⟨0,?_⟩
  simp [location,he]

omit [Fintype X] [NeZero L] in
theorem lifted_edge (hl : 3 ≤ L) (h : Cubic K s q) {x y : X} (hk : 0 < K x y)
    {e : Edge L} (hx : src e = s x) (hy : dst e = s y) (i : Axis) :
    q i x = (Mott.step e i:ℝ) := by
  obtain ⟨ha,hb⟩ := h.2 i x y hk
  refine lifted_unique hl ha ?_ hb ⟨across e i,?_⟩
  · obtain ⟨v,j,c⟩ := e
    by_cases he : j = i <;> cases c <;> norm_num [Mott.step,he]
  rw [location,location,← hx,← hy]
  exact_mod_cast (edge_lift e i).symm

end Mott.Spatial
