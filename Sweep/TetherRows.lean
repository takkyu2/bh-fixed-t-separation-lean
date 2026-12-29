module

public import Sweep.TetherNear

/-! # Agreement of incoming columns from the matched outgoing transitions -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Spatial
set_option synthInstance.maxSize 512


open Wind Wind.Resolvent Sweep.Chain Patch Scene Scene.Trial
open scoped Fin.NatCast
variable {L M R j k b : ℕ} [NeZero L] [NeZero M]
  {hl : width R ≤ L} {hm : width R ≤ M}
  {o u v : Site L} {a w : Site M}
  {X Y : Type} [Fintype X] [Fintype Y] {s : X → Site L} {t : Y → Site M}
  {H : X → Y → Prop} {x z : X} {y p : Y} {K : Matrix X X ℝ} {G : Matrix Y Y ℝ}


omit [NeZero L] in
theorem adjoint_inside (hk : Markov K) (hs : UnitRange K s) (o : Site L)
    (f : X → ℝ) (hx : distAt s o x + 1 ≤ k) :
    (Kᵀ *ᵥ f) x = ∑ z ∈ vicinityAt s o k, K z x * f z := by
  unfold mulVec dotProduct
  simp only [transpose_apply]
  refine (sum_subset (subset_univ _) ?_).symm
  intro z _ hz
  by_cases he : 0 < K z x
  · exact (hz (mem_vicinityAt.mpr ((sep_triangle _ (s x) _).trans
      ((Nat.add_le_add le_rfl ((sep_symm _ _).trans_le (hs _ _ he))).trans hx)))).elim
  rw [le_antisymm (not_lt.mp he) (hk.1 z x),zero_mul]

namespace Tether
variable (h : Tether hl hm s t o a j H)
include h

theorem fills (hk : k ≤ j) : FullOn H (vicinityAt s o k) (vicinityAt t a k) := by
  intro z hz
  obtain ⟨y,e⟩ := h.here _ ((mem_vicinityAt.mp hz).trans hk)
  exact ⟨y,mem_vicinityAt.mpr ((h.distance e).symm.trans_le (mem_vicinityAt.mp hz)),e⟩

theorem columns (hk : Markov K) (hg : Markov G)
    (hs : UnitRange K s) (ht : UnitRange G t)
    (hr : EqualRows (distAt s o) j H K G)
    (e : H x y) (hx : distAt s o x + 2 ≤ j)
    {f : X → ℝ} {g : Y → ℝ} (hf : ∀ ⦃z w⦄, H z w → f z = g w) :
    (Kᵀ *ᵥ f) x = (Gᵀ *ᵥ g) y := by
  have he : distAt t a y + 1 ≤ distAt s o x + 1 := by rw [h.distance e]
  have h₁ : distAt s o x + 1 ≤ j := by omega
  rw [adjoint_inside hk hs o _ (k:=distAt s o x+1) le_rfl,adjoint_inside hg ht a _ he]
  refine h.pair.sum (h.fills h₁) (h.rev.fills h₁) ?_
  intro z hz w _ eh
  have h₂ : distAt s o z + 1 ≤ j :=
    (Nat.add_le_add_right (mem_vicinityAt.mp hz) 1).trans hx
  have h₃ := hr.powers h.pair eh e h₂
  rw [pow_one,pow_one] at h₃
  rw [h₃,hf eh]

end Tether

end Mott.Spatial
