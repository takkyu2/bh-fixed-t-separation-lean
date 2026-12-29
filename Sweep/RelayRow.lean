module

public import Sweep.RelayNext

/-! # Equality of local Markov rows as functionals on the next layer -/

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


def EqualRows (p : X → ℕ) (k : ℕ) (R : X → Y → Prop)
    (K : Matrix X X ℝ) (H : Matrix Y Y ℝ) : Prop :=
  ∀ ⦃x y⦄, R x y → p x < k → ∀ (f : X → ℝ) (g : Y → ℝ),
    (∀ ⦃z w⦄, R z w → p z ≤ p x + 1 → f z = g w) →
      (K *ᵥ f) x = (H *ᵥ g) y

omit [Fintype X] in
theorem wire_forward (f : Perm X) (A : Finset X) (x : A) (hx : f x ∈ A) (u : A → ℝ) :
    (Resolvent.wire f A *ᵥ u) x = u ⟨f x,hx⟩ := by
  let a : A := ⟨f x,hx⟩
  have he (z : A) : f x = z.val ↔ a = z := by rw [← Subtype.val_inj]
  simp only [Resolvent.wire,mulVec,dotProduct,Matrix.of_apply,he,ite_mul,one_mul,zero_mul]
  rw [sum_ite_eq,ite_eq_left (mem_univ _)]

omit [Fintype X] in
theorem live_forward (ha : ∀ z, D.run c z ∈ A ↔ z ∈ A)
    (hb : ∀ z, D.run (complement D A c) z ∈ A ↔ z ∈ A)
    (x : A) (u : A → ℝ) :
    (live D A c *ᵥ u) x = (1/2:ℝ) *
      (u ⟨D.run c x,(ha x).mpr x.property⟩ +
        u ⟨D.run (complement D A c) x,(hb x).mpr x.property⟩) := by
  rw [live,smul_mulVec,add_mulVec,Pi.smul_apply,smul_eq_mul,Pi.add_apply,
    wire_forward _ _ _ ((ha x).mpr x.property),wire_forward _ _ _ ((hb x).mpr x.property)]

theorem Boards.equalRows (h : Boards D E c d p q n R)
    (ha : Wind.Resolvent.mesh (D.run c) P = B)
    (ha' : Wind.Resolvent.mesh (E.run d) P' = B')
    (hb : Alike p k R B B') (hk : k ≤ n) :
    EqualRows (fun z : B => p z) k (SubPair R B B') (live D B c) (live E B' d) := by
  intro x y e hx u v hu
  rw [live_forward (closed ha) (complement_closed D h.built ha),
    live_forward (closed ha') (complement_closed E h.built' ha')]
  exact congrArg ((1/2:ℝ) * ·) (congrArg₂ (· + ·)
    (hu (h.next e (hx.trans_le hk)) (h.left c x).1)
    (hu (h.alternate ha ha' hb hk e hx x.property) (h.left _ x).1))

end Mott.Spatial
