module

public import Sweep.CubeBill

/-! # Sums and cardinalities on matching parts of two finite boards -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Spatial
set_option synthInstance.maxSize 512

open Wind Wind.Resolvent Sweep.Chain
variable {X Y : Type} {R : X → Y → Prop} {x z : X} {y w : Y}
  {A B : Finset X} {A' B' : Finset Y} {n m k : ℕ}


def Flip (R : X → Y → Prop) : Y → X → Prop := fun y x => R x y

def Pairing (R : X → Y → Prop) : Prop :=
  ∀ ⦃x y z w⦄, R x y → R z w → (x = z ↔ y = w)

theorem Pairing.flip (h : Pairing R) : Pairing (Flip R) :=
  fun _ _ _ _ a b => (h a b).symm

def FullOn (R : X → Y → Prop) (A : Finset X) (B : Finset Y) :=
  ∀ x ∈ A, ∃ y ∈ B, R x y

theorem Pairing.sum {T : Type} [AddCommMonoid T] (h : Pairing R)
    (ha : FullOn R A A') (hb : FullOn (Flip R) A' A) {f : X → T} {g : Y → T}
    (he : ∀ x ∈ A, ∀ y ∈ A', R x y → f x = g y) :
    ∑ x ∈ A, f x = ∑ y ∈ A', g y := by
  choose j hj hr using ha
  refine sum_bij j hj (fun x hx z hz e => (h (hr x hx) (hr z hz)).mpr e) ?_
    (fun x hx => he _ hx _ (hj x hx) (hr x hx))
  intro y hy
  obtain ⟨x,hx,hh⟩ := hb y hy
  exact ⟨x,hx,(h (hr x hx) hh).mp rfl⟩

theorem Pairing.card (h : Pairing R) (ha : FullOn R A A') (hb : FullOn (Flip R) A' A) :
    #A = #A' := by
  simpa using h.sum ha hb (f := fun _ => (1:ℕ)) (g := fun _ => 1) (fun _ _ _ _ _ => rfl)

def SubPair (R : X → Y → Prop) (A : Finset X) (B : Finset Y) : A → B → Prop :=
  fun x y => R x y

theorem Pairing.sub (h : Pairing R) (A : Finset X) (B : Finset Y) :
    Pairing (SubPair R A B) :=
  fun _ _ _ _ a b => Subtype.ext_iff.trans ((h a b).trans Subtype.ext_iff.symm)

variable [Fintype Y]

def thru (R : X → Y → Prop) (A : Finset X) : Finset Y :=
  univ.filter fun y => ∃ x ∈ A, R x y

theorem thru_mem : y ∈ thru R A ↔ ∃ x ∈ A, R x y := by simp [thru]

theorem Pairing.thru_iff (h : Pairing R) (e : R x y) : y ∈ thru R A ↔ x ∈ A := by
  rw [thru_mem]
  refine ⟨?_,fun a => ⟨x,a,e⟩⟩
  rintro ⟨z,hz,f⟩
  exact (h f e).mpr rfl ▸ hz

theorem Pairing.thru_card (h : Pairing R) (ha : ∀ x ∈ A, ∃ y, R x y) :
    #(thru R A) = #A := by
  symm
  refine h.card ?_ (fun _ h => thru_mem.mp h)
  intro x hx
  obtain ⟨y,he⟩ := ha x hx
  exact ⟨y,(h.thru_iff he).mpr hx,he⟩

end Mott.Spatial
