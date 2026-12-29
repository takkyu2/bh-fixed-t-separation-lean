module

public import Sweep.ReadMeter

/-! # Restriction and independence of uniform site seeds -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Spatial
set_option synthInstance.maxSize 512

variable {X Y G : Type} [Fintype X] [Fintype Y] [Fintype G]


theorem noise_restrict [DecidableEq X] [DecidableEq Y] [Group G] {e : Y → X} (he : Function.Injective e)
    (f : (Y → G) → ℝ) :
    (unif (X → G)).eval (fun a => f (a ∘ e)) = (unif (Y → G)).eval f := by
  refine group_projection (fun a => a ∘ e) ?_ _ (unif_total _)
    (fun _ => mem_univ _) ?_ (fun _ => rfl) f
  · intro x y z
    simp only [funext_iff,Function.comp_apply,Pi.mul_apply,mul_left_inj]
  intro y _ _
  exact ⟨Function.extend e y 1,funext (fun i => he.extend_apply _ _ i)⟩

def splicePair (A : Finset X) (z : (X → G) × (X → G)) :=
  (fun x => if x ∈ A then z.1 x else z.2 x,
    fun x => if x ∈ A then z.2 x else z.1 x)

omit [Fintype G] [Fintype X] in
theorem splice_twice (A : Finset X) : Function.Involutive (splicePair (G := G) A) := by
  intro z
  ext x <;> by_cases hx : x ∈ A <;> simp [splicePair,hx]

theorem noise_split [DecidableEq X] [Nonempty G] {A B : Finset X} (hd : Disjoint A B)
    (f g : (X → G) → ℝ) (hf : ∀ a b, (∀ x ∈ A, a x = b x) → f a = f b)
    (hg : ∀ a b, (∀ x ∈ B, a x = b x) → g a = g b) :
    (unif (X → G)).eval (fun a => f a * g a) =
      (unif (X → G)).eval f * (unif (X → G)).eval g := by
  let e : Perm ((X → G) × (X → G)) :=
    ⟨splicePair A,splicePair A,splice_twice A,splice_twice A⟩
  have h (z : (X → G) × (X → G)) : f (e z).1 * g (e z).2 = f z.1 * g z.1 := by
    refine congrArg₂ (· * ·) (hf _ _ ?_) (hg _ _ ?_)
    · exact fun x hx => ite_eq_left hx
    exact fun x hx => ite_eq_right (fun h => disjoint_left.mp hd h hx)
  have ht := unif_equiv e (fun z => f z.1 * g z.2)
  simp only [h,unif_prod,Weighted.eval_const,unif_total,mul_one,Weighted.eval_mul,
    Weighted.eval_right] at ht
  exact ht

end Mott.Spatial
