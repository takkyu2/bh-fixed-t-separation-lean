module

public import Sweep.VisitTest

/-! # Testing a prescribed next-mark permutation with the untouched arcs monitored -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Marks
set_option synthInstance.maxSize 512

variable {p n k l r : ℕ} {f g : Wiring p} {P : Finset (Fin p)}
  {x y a b z : Fin p} {i j h : Fin r} {X : Fin r → Fin p} {τ : Wiring r}


def roots (X : Fin r → Fin p) := univ.image X

theorem root_mem (X : Fin r → Fin p) (i : Fin r) : X i ∈ roots X :=
  mem_image_of_mem _ (mem_univ _)

def Order (X : Fin r → Fin p) (τ : Wiring r) (f : Wiring p) :=
  ∀ h, nextPin f (roots X) (X h) = X (τ h)

def Aside (X : Fin r → Fin p) (i j : Fin r) (k : ℕ) (f : Wiring p) :=
  ∀ h, h ≠ i → h ≠ j → Reach f (roots X) (X h) k

variable (hx : Function.Injective X) (hn : i ≠ j) (he : FlipAt f g a b)
  (ha : Arc f (roots X) (X i) a) (hb : Arc f (roots X) (X j) b)
include hx hn he ha hb

theorem order_step (h : Fin r) :
    nextPin g (roots X) (X h) = nextPin f (roots X) (X (swap i j h)) := by
  by_cases hi : h = i
  · rw [hi,swap_apply_left]
    exact rerouted he ha hb (hx.ne hn)
  by_cases hj : h = j
  · rw [hj,swap_apply_right]
    exact rerouted he.swap hb ha (hx.ne hn.symm)
  rw [swap_apply_of_ne_of_ne hi hj]
  exact uncrossed he ha hb (hx.ne hi) (hx.ne hj)

theorem order_swap : Order X τ g ↔ Order X (τ * swap i j) f := by
  constructor
  · intro h z
    have hh := h (swap i j z)
    rwa [order_step hx hn he ha hb,swap_apply_self] at hh
  intro h z
  rw [order_step hx hn he ha hb,h,Perm.mul_apply,swap_apply_self]

theorem aside_iff : Aside X i j k g ↔ Aside X i j k f := by
  unfold Aside
  exact forall_congr' fun h => forall_congr' fun hi => forall_congr' fun hj =>
    side_iff he ha hb (hx.ne hn) (root_mem X h) (hx.ne hi) (hx.ne hj)

omit hx hn he ha hb

def observe (X : Fin r → Fin p) (i j : Fin r) (k : ℕ) (τ : Wiring r) (f : Wiring p) :=
  flag (Aside X i j k f ∧ Order X τ f)

def exchangeScore (X : Fin r → Fin p) (i j : Fin r) (k : ℕ) (τ : Wiring r) (f : Wiring p) :=
  observe X i j k (τ * swap i j) f - observe X i j k τ f

include hx hn in
theorem order_test (k : ℕ) (τ : Wiring r) :
    Test (roots X) (X i) (X j) (observe X i j k τ) (exchangeScore X i j k τ) := by
  refine ⟨root_mem _ _,root_mem _ _,hx.ne hn,fun _ => flag_unit _,?_,?_⟩
  · intro f
    unfold exchangeScore observe flag
    split <;> split <;> norm_num
  intro f g a b he ha hb
  unfold exchangeScore observe
  rw [aside_iff hx hn he ha hb,order_swap hx hn he ha hb]

end Mott.Marks
