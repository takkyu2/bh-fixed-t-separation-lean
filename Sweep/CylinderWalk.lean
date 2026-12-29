module

public import Sweep.CyclicMetric

/-! # Passages through nested shells including the temporal seam -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott.Cylinder
set_option synthInstance.maxSize 512

open BoxGrid
variable {Ω κ : Type} {b c d k n r R H a m : ℕ}
  {x y z X Y Z : Node} {U V W : Finset Node}
  {P : Weighted Ω} {D θ ε : ℝ} {test : Ω → Node → Prop}


variable {A Q : Node → Prop} {G : ℕ → Node → Prop}


inductive Walk (m : ℕ) (A : Node → Prop) (x : Node) : Node → Prop
  | start (h : x.1 < m) : Walk m A x x
  | step {u v : Node} (h : Walk m A x u) (ha : A u) (hv : Within m 1 u v) : Walk m A x v

theorem Walk.left (h : Walk m A x y) : x.1 < m := by
  induction h with
  | start h => exact h
  | step _ _ _ ih => exact ih

theorem Walk.right (h : Walk m A x y) : y.1 < m := by
  cases h with
  | start h => exact h
  | step _ _ he => exact he.right

theorem Walk.before (h : Walk m A x y) (hn : x ≠ y) :
    ∃ z, Within m 1 y z ∧ A z := by
  cases h with
  | start => exact (hn rfl).elim
  | step _ ha hv => exact ⟨_,hv.symm,ha⟩

theorem Walk.cross (h : Walk m A x y) (hx : Q x) (hy : ¬Q y) :
    ∃ u v, Walk m A x u ∧ Walk m A x v ∧ Q u ∧ ¬Q v ∧ Within m 1 u v := by
  induction h with
  | start => exact (hy hx).elim
  | @step u v h ha hv ih =>
    by_cases hu : Q u
    · exact ⟨u,v,h,h.step ha hv,hu,hy,hv⟩
    exact ih hu

theorem Walk.out (h : Walk m A x y) (hy : ¬Near R x.2 y.2) :
    ∃ w, Walk m A x w ∧ Shell x.2 R w.2 := by
  obtain ⟨u,v,_,hv,hq,hn,he⟩ := h.cross (Q := fun z => Near R x.2 z.2) (Near.refl _ _) hy
  exact ⟨v,hv,hq.trans he.space,hn⟩

def Rim (m R : ℕ) (o z : Node) := Within m (R+1) o z ∧ ¬Within m R o z

theorem Walk.into (h : Walk m A x y) (hx : ¬Within m R x y) :
    ∃ w, Walk m A x w ∧ Rim m R y w := by
  obtain ⟨u,v,hu,_,hq,hn,he⟩ := h.cross (Q := fun z => ¬Within m R y z)
    (fun hz => hx hz.symm) (not_not.mpr (Within.refl _ h.right))
  exact ⟨u,hu,(not_not.mp hn).trans he.symm,hq⟩

theorem Rim.gap {i j : ℕ} {o : Node} (hx : Rim m (R*i) o x) (hy : Rim m (R*j) o y)
    (hij : i ≠ j) (hb : H < R) : ¬Within m H x y := by
  intro hn
  rcases Nat.lt_or_gt_of_ne hij with h|h
  · have ht := Nat.mul_le_mul_left R h
    rw [Nat.mul_succ] at ht
    exact hy.2 ((hx.1.trans hn).mono (by omega))
  have ht := Nat.mul_le_mul_left R h
  rw [Nat.mul_succ] at ht
  exact hx.2 ((hy.1.trans hn.symm).mono (by omega))

def SafeAt (m b R : ℕ) (A : Node → Prop) (x : Node) :=
  ∀ y, Within m R x y → A (up b y)

theorem SafeAt.shift (h : SafeAt m b R A x) (he : Within m a x y) (hs : a+r ≤ R) :
    SafeAt m b r A y :=
  fun z hz => h z ((he.trans hz).mono hs)

end Mott.Cylinder
