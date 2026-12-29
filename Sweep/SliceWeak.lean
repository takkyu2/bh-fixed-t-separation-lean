module

public import Sweep.SliceScore

/-! # Testing conditional increments by arbitrary signs on the common records -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Weighted
set_option synthInstance.maxSize 512


variable {Ω Ξ A : Type} {P : Weighted Ω} {Q : Weighted Ξ} {W : Weighted A}
  {Z : Ω → A} {Y : Ξ → A} {G : Ω → Prop} {H : Ξ → Prop} {z : A} {b : ℝ}

namespace Panel
variable (h : Panel P Z G W)
include h


theorem dual {f : Ω → ℝ} {e c : ℝ}
    (hG : P.event (fun x => ¬G x) ≤ e) (hb : 0 ≤ b) (hf : ∀ x ∈ P.dom, |f x| ≤ b)
    (ht : ∀ g : Ω → ℝ, sees Z g → (∀ x ∈ P.dom, |g x| ≤ 1) →
      |P.eval (fun x => g x * f x)| ≤ c) :
    W.eval (fun z => |(P.sectionAt Z G z).eval f|) ≤ c + b * e := by
  obtain ⟨v,hv,he⟩ := attain (P:=P) (Z:=Z) (G:=G) (W:=W) f
  let g := fun x => v (Z x) * factor P Z G W (Z x)
  have hg (x : Ω) : |g x| ≤ 1 := by
    unfold g
    rw [abs_mul,abs_of_nonneg (h.range_factor (Z x)).1]
    exact (mul_le_of_le_one_left (h.range_factor _).1 (hv _)).trans (h.range_factor _).2
  have hv' := (le_abs_self _).trans (ht g
    (fun x y hxy => by unfold g; rw [hxy]) (fun x _ => hg x))
  rw [he]
  have hx : W.eval (fun z => (P.sectionAt Z G z).eval fun x => v (Z x) * f x) =
      W.eval (fun z => v z * (P.sectionAt Z G z).eval f) := by
    refine W.eval_congr fun z _ => ?_
    rw [← eval_mul]
    exact eval_congr _ fun x h₁ => by rw [(section_mem.mp h₁).2.2]
  rw [hx,rewrite_eval]
  refine le_trans ?_ (add_le_add hv' (mul_le_mul_of_nonneg_left hG hb))
  rw [event_flag,← eval_mul,← eval_add]
  refine P.eval_mono fun x h₁ => ?_
  by_cases h₂ : G x
  · rw [ite_eq_left h₂,flag_zero (not_not.mpr h₂),mul_zero,add_zero]
  rw [ite_eq_right h₂,flag_one h₂,mul_one,← neg_le_iff_add_nonneg']
  refine (neg_le_abs _).trans ?_
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (hg x)).trans (hf x h₁)

end Panel

end Mott.Weighted
