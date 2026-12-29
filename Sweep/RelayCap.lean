module

public import Sweep.RelayCut

/-! # Uniform size bounds for all observed coefficients -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Spatial
set_option synthInstance.maxSize 512

open Wind Wind.Resolvent Sweep.Chain
variable {X Y : Type} {R : X → Y → Prop} {x z : X} {y w : Y}
  {A B : Finset X} {A' B' : Finset Y} {n m k : ℕ}

variable {ι κ : Type} [DecidableEq ι] [DecidableEq κ]
  {D : Switches ι X} {E : Switches κ Y} {c : Toss ι} {d : Toss κ}
  {p : X → ℕ} {q : Y → ℕ}

variable [Fintype X] [Fintype Y]

variable {P : Finset X} {P' : Finset Y} {l : ℕ}

variable {L M : ℕ} {s : X → Site L} {t : Y → Site M}
  {u o : Site L} {v a : Site M} {g : Axis → X → ℝ} {j : Axis → Y → ℝ}


def fieldCap (Q k : ℕ) := (Q:ℝ) * (k+1:ℝ)

theorem fieldCap_nn (Q k : ℕ) : 0 ≤ fieldCap Q k := by unfold fieldCap; positivity

theorem shift_size {i : Axis} {Q : ℕ} (hs : Crowded s Q) (hg : ∀ x, |g i x| ≤ 1)
    (f : Perm X) (u o : Site L) :
    |shiftFields s g f i o u| ≤ Q := by
  have hh (z : X) (y : Site L) : |-g i z * probe y (atBase s (g i) f z)| ≤ 1 := by
    unfold probe flag
    split
    · rw [mul_one,abs_neg]; exact hg z
    simp
  exact (root_size hs zero_le_one hh o u).trans_eq (mul_one _)

theorem LocalTerm.size {Q : ℕ} {r : ℝ} (hd : D.Built) (hf : Embedded D s g)
    (hs : Crowded s Q) (hr : 0 < r) (hu : r ≤ 1/2) (c : Toss ι) (P : Finset X)
    (m k : ℕ) (b : LocalTerm) (i : Axis) (o u : Site L) :
    |b.field D s g m k r c P i o u| ≤ fieldCap Q k := by
  have hg (x) := (hf.2 i c x).1
  have hq : (Q:ℝ) ≤ fieldCap Q k := le_mul_of_one_le_right (Nat.cast_nonneg _)
    (le_add_of_nonneg_left (Nat.cast_nonneg k))
  cases b
  · exact (shift_size hs hg _ _ _).trans hq
  · exact (ring_size hs hg _ _ _ _).trans hq
  · exact (ring_size hs hg _ _ _ _).trans hq
  let B := Wind.Resolvent.mesh (D.run c) P
  let C := corePart D m B
  have h₁ : Wind.Resolvent.mesh (D.run c) P = B := rfl
  have h₂ := mesh_invariant (core_isolated D h₁ m).2.1
  refine (hit_size (live_markov D hd h₂) ((live_cubic D hf C c).2 i) (crowded_place hs C)
    (show 1/2 ≤ 1-r by linarith) (by linarith) k o u).trans ?_
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (Nat.cast_nonneg Q)

end Mott.Spatial
