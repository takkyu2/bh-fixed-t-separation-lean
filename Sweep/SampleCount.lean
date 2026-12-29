module

public import Sweep.SampleControl

/-! # Counting all marked successor permutations without double counting -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Marks
set_option synthInstance.maxSize 512

variable {p n k l r : ℕ} {f g : Wiring p} {P : Finset (Fin p)}
  {x y a b z : Fin p} {i j h : Fin r} {X : Fin r → Fin p} {τ : Wiring r}


theorem order_unique (hx : Function.Injective X) (f : Wiring p) : ∃! τ, Order X τ f := by
  have hh (i) : ∃ j, nextPin f (roots X) (X i) = X j := by
    obtain ⟨j,_,hj⟩ := mem_image.mp (next_mem f (root_mem X i))
    exact ⟨j,hj.symm⟩
  choose t ht using hh
  have hi : Function.Injective t := by
    intro i j he
    apply hx
    apply (nextPin f (roots X)).injective
    rw [ht,ht,he]
  refine ⟨Equiv.ofBijective t hi.bijective_of_finite,ht,?_⟩
  intro e he
  exact Equiv.ext fun i => hx ((he i).symm.trans (ht i))

theorem sum_outcome (X : Fin r → Fin p) (k : ℕ) (f : Wiring p) :
    ∑ τ, outcome X k τ f = flag (Function.Injective X ∧ ∀ i, Long k f (X i)) := by
  by_cases h : Function.Injective X ∧ ∀ i, Long k f (X i)
  · obtain ⟨τ,ht,hu⟩ := order_unique h.1 f
    rw [sum_eq_single_of_mem τ (mem_univ _),outcome,flag_one h,
      flag_one (And.intro h.1 (And.intro h.2 ht))]
    exact fun e _ hn => flag_zero fun hh => hn (hu e hh.2.2)
  rw [flag_zero h]
  exact sum_eq_zero fun _ _ => flag_zero fun hh => h ⟨hh.1,hh.2.1⟩

theorem score_all [NeZero p] (k r : ℕ) (f : Wiring p) :
    |(∑ τ : Wiring r, score k τ f) - (Marked.mass k f)^r| ≤ (r:ℝ)^2 * (1/(p:ℝ)) := by
  unfold score
  rw [← sample_all f k r,← (unif (Fin r → Fin p)).eval_sum univ (fun τ X => outcome X k τ f)]
  have hh := apart_error f 0 r
  rw [Nat.cast_zero,zero_add] at hh
  refine Weighted.eval_close _ hh fun X _ => ?_
  rw [sum_outcome]
  by_cases hx : Function.Injective X
  · simp only [hx,true_and,sub_self,abs_zero]
    exact flag_nonneg _
  have hn : ¬ Apart X 0 f := fun h => hx h.inj
  rw [flag_one hn,flag_zero (show ¬(Function.Injective X ∧ ∀ i, Long k f (X i)) from
    fun h => hx h.1),zero_sub,abs_neg,abs_of_nonneg (flag_nonneg _)]
  exact (flag_unit _).2

end Mott.Marks
