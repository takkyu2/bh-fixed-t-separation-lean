module

public import Sweep.RelayRow

/-! # Matching lazy paths and their first current observations without identifying the ambient types -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Spatial
set_option synthInstance.maxSize 512

open Wind Wind.Resolvent Sweep.Chain
variable {X Y : Type} {R : X → Y → Prop} {x z : X} {y w : Y}
  {A B : Finset X} {A' B' : Finset Y} {n m k : ℕ}

variable [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  {p : X → ℕ} {K : Matrix X X ℝ} {H : Matrix Y Y ℝ} {u : X → ℝ} {v : Y → ℝ}


theorem EqualRows.lazy (h : EqualRows p k R K H) :
    EqualRows p k R (slow K) (slow H) := by
  intro x y e hx f g he
  rw [slow_apply,slow_apply,h e hx f g he,he e (by omega)]

omit [DecidableEq X] [DecidableEq Y] in
theorem EqualRows.marked (h : EqualRows p k R K H) (hu : ∀ ⦃a b⦄, R a b → u a = v b) :
    EqualRows p k R (Sweep.Chain.mark K u) (Sweep.Chain.mark H v) := by
  intro x y e hx f g he
  have hh := h e hx f g he
  simp only [Sweep.Chain.mark,mulVec,dotProduct,Matrix.of_apply,mul_assoc,← mul_sum] at hh ⊢
  rw [hh,hu e]

theorem EqualRows.powers (h : EqualRows p k R K H) (hr : Pairing R)
    (e : R x y) (e' : R z w) (hx : p x + n ≤ k) :
    (K^n) x z = (H^n) y w := by
  induction n generalizing x y with
  | zero => simp [Matrix.one_apply,hr e e']
  | succ n ih =>
    rw [pow_succ',pow_succ']
    exact h e (by omega) (fun a => (K^n) a z) (fun b => (H^n) b w)
      (fun _ _ h' ht => ih h' (by omega))

theorem EqualRows.first (h : EqualRows p k R K H) (hr : Pairing R)
    (hu : ∀ ⦃a b⦄, R a b → u a = v b) (e : R x y) (e' : R z w) (hx : p x + n ≤ k) :
    Sweep.Chain.first K u n x z = Sweep.Chain.first H v n y w := by
  induction n generalizing x y with
  | zero => simp [Sweep.Chain.first,walk]
  | succ n ih =>
    rw [first_succ,first_succ,Matrix.add_apply,Matrix.add_apply]
    exact congrArg₂ (· + ·)
      (h.lazy e (by omega) (fun a => Sweep.Chain.first K u n a z)
        (fun b => Sweep.Chain.first H v n b w) (fun _ _ h' ht => ih h' (by omega)))
      (h.marked hu e (by omega) (fun a => (slow K^n) a z)
        (fun b => (slow H^n) b w) (fun _ _ h' ht => h.lazy.powers hr h' e' (by omega)))

theorem EqualRows.reading (h : EqualRows p k R K H) (hr : Pairing R)
    (hu : ∀ ⦃a b⦄, R a b → u a = v b) (e : R x y) (hx : p x + n ≤ k) (r : ℝ) :
    Sweep.Chain.reading K r n u x = Sweep.Chain.reading H r n v y := by
  refine sum_congr rfl fun j hj => congrArg (stages r j / (j+1) * ·) ?_
  exact h.first hr hu e e (Nat.add_le_add_left (mem_range.mp hj) _ |>.trans hx)

end Mott.Spatial
