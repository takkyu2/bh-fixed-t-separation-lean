module

public import Sweep.RelayTerms

/-! # An exactly local approximation with no random marks -/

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


def LocalTerm.approx (D : Switches ι X) (s : X → Site L) (g : Axis → X → ℝ)
    (m k l : ℕ) (r : ℝ) (c : Toss ι) (b : LocalTerm) :=
  b.field D s g m k r c (lasting (D.run c) l)

theorem Lens.approx (h : Lens D E c d s t g j u o v a n R)
    (hn : k+m+1+l ≤ n) (r : ℝ) (b : LocalTerm) (i : Axis) :
    b.approx D s g m k l r c i o u = b.approx E t j m k l r d i a v := by
  refine h.field ?_ (by omega) r b i
  rw [lasting_invariant,lasting_invariant]
  exact h.lasting hn

theorem at_self (hd : D.Built) (hf : Embedded D s g) (c : Toss ι) (u o : Site L) (n : ℕ) :
    Lens D D c c s s g g u o u o n Eq where
  toRelay := Relay.diag c (gentle_at hf u) n
  built := hd
  built' := hd
  tight := tight_at hd hf c u
  tight' := tight_at hd hf c u
  same _ _ := by rintro rfl; rfl
  value _ _ := by rintro rfl; exact fun _ => rfl

theorem match_approx (hd : D.Built) (hf : Embedded D s g)
    (h : matchWindow s u (k+m+1) (Wind.Resolvent.mesh (D.run c) P) (lasting (D.run c) l))
    (r : ℝ) (b : LocalTerm) (i : Axis) (o : Site L) :
    b.field D s g m k r c P i o u = b.approx D s g m k l r c i o u := by
  refine (at_self hd hf c u o (k+m+1)).field ?_ le_rfl r b i
  rw [lasting_invariant]
  rintro x _ rfl hx
  exact h x hx

end Mott.Spatial
