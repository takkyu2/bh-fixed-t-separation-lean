module

public import Sweep.RelayPair
public import Sweep.FarWindow

/-! # Two locally matching realizations including all possible switch edges -/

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


def MayStep (D : Switches ι X) (x z : X) := ∃ c, D.run c x = z

def Gentle (D : Switches ι X) (p : X → ℕ) :=
  ∀ c x, p (D.run c x) ≤ p x + 1 ∧ p x ≤ p (D.run c x) + 1

structure Relay (D : Switches ι X) (E : Switches κ Y) (c : Toss ι) (d : Toss κ)
    (p : X → ℕ) (q : Y → ℕ) (n : ℕ) (R : X → Y → Prop) : Prop where
  pair : Pairing R
  here : ∀ x, p x ≤ n → ∃ y, R x y
  there : ∀ y, q y ≤ n → ∃ x, R x y
  height : ∀ ⦃x y⦄, R x y → p x = q y
  step : ∀ ⦃x y z w⦄, R x y → R z w → (D.run c x = z ↔ E.run d y = w)
  may : ∀ ⦃x y z w⦄, R x y → R z w → (MayStep D x z ↔ MayStep E y w)
  left : Gentle D p
  right : Gentle E q

theorem Relay.flip (h : Relay D E c d p q n R) :
    Relay E D d c q p n (Flip R) where
  pair := h.pair.flip
  here := h.there
  there := h.here
  height _ _ a := (h.height a).symm
  step _ _ _ _ a b := (h.step a b).symm
  may _ _ _ _ a b := (h.may a b).symm
  left := h.right
  right := h.left

theorem Relay.diag (c : Toss ι) (h : Gentle D p) (n : ℕ) :
    Relay D D c c p p n Eq where
  pair _ _ _ _ := by rintro rfl rfl; rfl
  here x _ := ⟨x,rfl⟩
  there x _ := ⟨x,rfl⟩
  height _ _ := by rintro rfl; rfl
  step _ _ _ _ := by rintro rfl rfl; rfl
  may _ _ _ _ := by rintro rfl rfl; rfl
  left := h
  right := h

def Alike (p : X → ℕ) (k : ℕ) (R : X → Y → Prop) (A : Finset X) (B : Finset Y) :=
  ∀ ⦃x y⦄, R x y → p x ≤ k → (x ∈ A ↔ y ∈ B)

theorem Relay.alike (h : Relay D E c d p q n R) (ha : Alike p k R A A') :
    Alike q k (Flip R) A' A :=
  fun _ _ r a => (ha r ((h.height r).trans_le a)).symm

theorem Relay.next (h : Relay D E c d p q n R) (r : R x y) (hx : p x < n) :
    R (D.run c x) (E.run d y) := by
  obtain ⟨w,hw⟩ := h.here _ ((h.left c x).1.trans hx)
  exact ((h.step r hw).mp rfl).symm ▸ hw

end Mott.Spatial
