module

public import Sweep.RelayLens

/-! # Four coefficient fields with a common observation radius -/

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


inductive LocalTerm where
  | shift
  | missed
  | fringe
  | hit
  deriving DecidableEq

def LocalTerm.radius (m k : ℕ) : LocalTerm → ℕ
  | .shift => 1
  | .missed | .fringe => m
  | .hit => k

def LocalTerm.field (D : Switches ι X) (s : X → Site L) (g : Axis → X → ℝ)
    (m k : ℕ) (r : ℝ) (c : Toss ι) (P : Finset X) (i : LocalTerm) :=
  let B := Wind.Resolvent.mesh (D.run c) P
  let C := corePart D m B
  match i with
  | .shift => shiftFields s g (D.run c)
  | .missed => ringFields s g (D.run c) (skipped D m c P)
  | .fringe => ringFields s g (D.run c) (B \ C)
  | .hit => returnFields D r s g C c k

theorem Lens.field (h : Lens D E c d s t g j u o v a n R)
    (hb : Alike (distAt s u) (k+m+1) R (Wind.Resolvent.mesh (D.run c) P)
      (Wind.Resolvent.mesh (E.run d) P')) (hn : k+m+1 ≤ n) (r : ℝ)
    (b : LocalTerm) (i : Axis) :
    b.field D s g m k r c P i o u = b.field E t j m k r d P' i a v := by
  let B := Wind.Resolvent.mesh (D.run c) P
  let B' := Wind.Resolvent.mesh (E.run d) P'
  have h₁ : Wind.Resolvent.mesh (D.run c) P = B := rfl
  have h₂ : Wind.Resolvent.mesh (E.run d) P' = B' := rfl
  have hc := h.core h₁ h₂ hb hn (show k+m < k+m+1 by omega)
  cases b
  · exact h.shift (by omega) i
  · exact h.ring (by omega : m ≤ n) (h.skipped hb hn (show k+m < k+m+1 by omega))
      (fun _ hz => short_skipped _ hz) i
  · have hf : Alike (distAt s u) k R (B \ corePart D m B) (B' \ corePart E m B') := by
      intro x y e hx
      exact mem_sdiff.trans ((and_congr (hb e (by omega))
        (not_congr (hc e hx))).trans mem_sdiff.symm)
    exact h.ring (by omega : m ≤ n) hf (fun _ hz => short_excluded _ h₁ hz) i
  exact h.hit (mesh_invariant (core_isolated D h₁ m).2.1)
    (mesh_invariant (core_isolated E h₂ m).2.1) hc (by omega) i r

end Mott.Spatial
