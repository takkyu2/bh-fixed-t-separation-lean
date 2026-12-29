module

public import Sweep.RationPanel

/-! # Testing the coupled records on a representative drawn conditionally from one box -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Weighted
set_option synthInstance.maxSize 512


variable {Ω Ξ A : Type} {P : Weighted Ω} {Q : Weighted Ξ} {W : Weighted A}
  {Z : Ω → A} {Y : Ξ → A} {G : Ω → Prop} {H : Ξ → Prop} {z : A} {b : ℝ}


variable {V : A → Weighted Ω} {δ : ℝ} (hv : ∀ z ∈ W.dom, (V z).total = 1)

include hv in
theorem first_eval (g : A → ℝ) :
    (W.joint V).eval (fun y => g y.1) = W.eval g := by
  rw [joint_eval]
  exact W.eval_congr fun z hz => const_eval _ (hv z hz) (g z)

include hv in
theorem loses.first {g : A → ℝ} (hg : W.loses g δ b) :
    (W.joint V).loses (fun y => g y.1) δ b := by
  intro a ha hc
  rw [joint_eval] at hc ⊢
  simp only [eval_right]
  refine hg _ ?_ hc
  intro z hz
  exact eval_between _ (hv z hz) (fun x hx => ha (z,x) (W.mem_joint.mpr ⟨hz,hx⟩))

theorem loses.exclude {g : Ω → ℝ} (hg : P.loses g δ b) {E : Ω → Prop}
    (he : P.event E ≤ δ) :
    P.eval (fun x => flag (E x) * |g x|) ≤ b := by
  refine hg _ (fun x _ => ?_) he
  unfold flag
  split <;> norm_num

theorem loses.abs_eval {g : Ω → ℝ} (hg : P.loses g δ b) {E : Ω → Prop}
    (he : P.event E ≤ δ) {u : Ω → ℝ} (hu : ∀ x ∈ P.dom, 0 ≤ u x)
    (hh : ∀ x ∈ P.dom, ¬E x → |g x| ≤ u x) :
    |P.eval g| ≤ b + P.eval u := by
  refine (P.abs_eval _).trans (le_trans ?_ (add_le_add (hg.exclude he) le_rfl))
  rw [← eval_add]
  refine P.eval_mono fun x hx => ?_
  by_cases ha : E x
  · rw [flag_one ha,one_mul]
    exact le_add_of_nonneg_right (hu _ hx)
  rw [flag_zero ha,zero_mul,zero_add]
  exact hh _ hx ha

end Mott.Weighted
