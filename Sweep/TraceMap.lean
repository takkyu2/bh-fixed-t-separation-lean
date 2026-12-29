module

public import Sweep.TagSector

/-! # Products restricted to an embedded set of marked configurations -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott.Tags
set_option synthInstance.maxSize 512

variable {I J A B : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {n : ℕ} {e : I ↪ J} {U V : Matrix I I ℝ} {H G : Matrix J J ℝ}

structure ByMap (e : I ↪ J) (U : Matrix I I ℝ) (H : Matrix J J ℝ) : Prop where
  hit : ∀ i j, H (e i) (e j) = U i j
  miss : ∀ y, y ∉ Set.range e → ∀ z, H y z = 0

omit [DecidableEq I] [DecidableEq J] in
theorem ByMap.mul (h : ByMap e U H) (g : ByMap e V G) : ByMap e (U*V) (H*G) := by
  constructor
  · intro i j
    rw [Matrix.mul_apply,Matrix.mul_apply]
    symm
    refine Fintype.sum_of_injective e e.injective _ _ (fun y hy => ?_) (fun l => ?_)
    · rw [g.miss y hy,mul_zero]
    rw [h.hit,g.hit]
  intro y hy z
  simp only [Matrix.mul_apply,h.miss y hy,zero_mul,sum_const_zero]

theorem ByMap.run {T : A → Matrix I I ℝ} {R : B → Matrix J J ℝ}
    {p : Fin (n+1) → A} {q : Fin (n+1) → B} (h : ∀ i, ByMap e (T (p i)) (R (q i))) :
    ByMap e (run T p) (run R q) := by
  induction n with
  | zero => rw [run_single,run_single]; exact h 0
  | succ n ih =>
    rw [← Fin.cons_self_tail p,← Fin.cons_self_tail q,run_cons,run_cons]
    exact (h _).mul (ih (fun i => h i.succ))

end Mott.Tags

