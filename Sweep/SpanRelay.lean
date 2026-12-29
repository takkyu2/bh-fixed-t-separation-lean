module

public import Sweep.RelayZone
public import Sweep.RouteChart

/-! # Local communication on a set of retained states -/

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



open Patch
variable {u : ℕ} {f : X → ℝ} {g : Y → ℝ}


def flatOn (D : Switches ι X) (A : Finset X) (p : X → ℕ) (u : ℕ) (f : X → ℝ) :=
  ∀ t x, x ∈ A → D.run t x ∈ A → p x ≤ u → f (D.run t x) = f x

def spanSize (u : ℕ) := width (u+1)^3*u

def reaches (D : Switches ι X) (A : Finset X) (p : X → ℕ) (u : ℕ) :=
  ∃ r ≤ u, ∃ x ∈ A, p x ≤ r ∧
    ∀ z ∈ A, p z ≤ r+1 → ∀ f, flatOn D A p u f → f x = f z

def spanned [Fintype X] (D : Switches ι X) (A : Finset X) (p : X → ℕ) (u : ℕ) :=
  #(univ.filter fun x => p x ≤ u+1) ≤ spanSize u ∧ reaches D A p u

def pullTest (R : X → Y → Prop) (g : Y → ℝ) (x : X) :=
  if e : ∃ y, R x y then g e.choose else 0

theorem Pairing.pull (hh : Pairing R) (he : R x y) (g : Y → ℝ) : pullTest R g x = g y := by
  rw [pullTest,dite_eq_left (show ∃ y, R x y from ⟨y,he⟩)]
  exact congrArg g ((hh (Exists.choose_spec _) he).mp rfl)

variable (h : Relay D E c d p q n R)
include h

theorem Relay.flat (hu : u+1 ≤ n) (ha : Alike p (u+1) R A A')
    (hg : flatOn E A' q u g) : flatOn D A p u (pullTest R g) := by
  intro t x hx hz hp
  have hn := (h.left t x).1.trans (Nat.succ_le_succ hp)
  obtain ⟨y,hy⟩ := h.here x (by omega)
  obtain ⟨w,hw⟩ := h.here _ (hn.trans hu)
  rw [h.pair.pull hw,h.pair.pull hy]
  obtain ⟨t',ht⟩ := (h.may hy hw).mp ⟨t,rfl⟩
  rw [← ht]
  exact hg t' y ((ha hy (by omega)).mp hx) (ht.symm ▸ (ha hw hn).mp hz)
    ((h.height hy).symm.trans_le hp)

theorem Relay.reaches (hu : u+1 ≤ n) (ha : Alike p (u+1) R A A')
    (hs : Spatial.reaches D A p u) : Spatial.reaches E A' q u := by
  obtain ⟨r,hr,x,hx,hp,hf⟩ := hs
  obtain ⟨y,hy⟩ := h.here x (by omega)
  refine ⟨r,hr,y,(ha hy (by omega)).mp hx,(h.height hy).symm.trans_le hp,?_⟩
  intro w hw hq g hg
  obtain ⟨z,hz⟩ := h.there w (by omega)
  have hb := (h.height hz).trans_le hq
  rw [← h.pair.pull hy g,← h.pair.pull hz g]
  exact hf _ ((ha hz (by omega)).mpr hw) hb _ (h.flat hu ha hg)

variable [Fintype X] [Fintype Y]

theorem Relay.frame (hu : u+1 ≤ n) : FullOn R
    (univ.filter fun x => p x ≤ u+1) (univ.filter fun y => q y ≤ u+1) := by
  intro x hx
  obtain ⟨y,hy⟩ := h.here x ((mem_filter.mp hx).2.trans hu)
  exact ⟨y,mem_filter.mpr ⟨mem_univ _,(h.height hy).symm.trans_le (mem_filter.mp hx).2⟩,hy⟩

theorem Relay.span_iff (hu : u+1 ≤ n) (ha : Alike p (u+1) R A A') :
    spanned D A p u ↔ spanned E A' q u := by
  rw [spanned,spanned,h.pair.card (h.frame hu) (h.flip.frame hu)]
  exact and_congr_right' ⟨h.reaches hu ha,h.flip.reaches hu (h.alike ha)⟩

end Mott.Spatial
