module

public import Mott.Chart
public import Mott.Uniform

/-! # Uniform random maps with equally sized fibres -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Spatial
set_option synthInstance.maxSize 512



theorem group_projection {X Y : Type} [Fintype X] [Group X] (f : X → Y)
    (hc : ∀ x y z, f (x*z) = f (y*z) ↔ f x = f y) (P : Weighted Y)
    (ht : P.total = 1) (hm : ∀ x, f x ∈ P.dom)
    (hs : ∀ y ∈ P.dom, P.w y ≠ 0 → ∃ x, f x = y)
    (hw : ∀ x, P.w (f x) = P.w (f 1)) (g : Y → ℝ) :
    (unif X).eval (fun x => g (f x)) = P.eval g := by
  let Q := (unif X).push f
  have hq (x : X) : Q.w (f x) = Q.w (f 1) := by
    change (unif X).eval (fun a => flag (f a = f x)) = (unif X).eval _
    rw [← unif_equiv (Equiv.mulRight x)]
    refine (unif X).eval_congr fun a _ => ?_
    have he := hc a 1 x
    rw [one_mul] at he
    exact congrArg flag (propext he)
  have he (g : Y → ℝ) : P.eval g = ∑ y ∈ Q.dom, P.w y * g y := by
    symm
    refine sum_subset ?_ ?_
    · intro y hy
      obtain ⟨x,_,rfl⟩ := mem_image.mp hy
      exact hm _
    intro y hy hn
    refine mul_eq_zero_of_left (Classical.byContradiction fun h => ?_) _
    obtain ⟨x,rfl⟩ := hs y hy h
    exact hn (mem_image_of_mem f (mem_univ x))
  have hz := he (fun _ => 1)
  rw [Weighted.eval_const,ht,mul_one] at hz
  have hh : Q.total = 1 := ((unif X).push_total f).trans (unif_total _)
  have hi : P.w (f 1) = Q.w (f 1) := by
    have hl : (∑ _y ∈ Q.dom, P.w (f 1)) = ∑ _y ∈ Q.dom, Q.w (f 1) := by
      rw [show (∑ _y ∈ Q.dom, P.w (f 1)) = _ from
        (sum_congr rfl (g := fun y => P.w y * 1) fun y hy => by
          obtain ⟨x,_,rfl⟩ := mem_image.mp hy
          rw [mul_one,hw x]),← hz,← hh]
      refine sum_congr rfl fun y hy => ?_
      obtain ⟨x,_,rfl⟩ := mem_image.mp hy
      exact hq _
    have hp : Q.dom.Nonempty := ⟨_,mem_image_of_mem f (mem_univ 1)⟩
    rw [sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at hl
    exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (card_pos.mpr hp).ne') hl
  rw [← Weighted.push_eval _ f,he]
  refine sum_congr rfl fun y hy => ?_
  obtain ⟨x,_,rfl⟩ := mem_image.mp hy
  exact congrArg (· * g (f x)) ((hq x).trans (hi.symm.trans (hw x).symm))

end Mott.Spatial
