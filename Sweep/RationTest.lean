module

public import Sweep.GustAnchor

/-! # Quantitative absolute continuity of first moments -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Weighted
set_option synthInstance.maxSize 512


variable {Ω Ξ A : Type} {P : Weighted Ω} {Q : Weighted Ξ} {W : Weighted A}
  {Z : Ω → A} {Y : Ξ → A} {G : Ω → Prop} {H : Ξ → Prop} {z : A} {b : ℝ}


def loses (P : Weighted Ω) (f : Ω → ℝ) (δ b : ℝ) :=
  ∀ a : Ω → ℝ, (∀ x ∈ P.dom, a x ∈ Set.Icc (0:ℝ) 1) → P.eval a ≤ δ →
    P.eval (fun x => a x * |f x|) ≤ b

variable {f g : Ω → ℝ} {δ : ℝ}

theorem loses.mono (h : P.loses f δ b) (hg : ∀ x ∈ P.dom, |g x| ≤ |f x|) :
    P.loses g δ b :=
  fun _ ha hd => le_trans (P.eval_mono fun x hx =>
    mul_le_mul_of_nonneg_left (hg x hx) (ha x hx).1) (h _ ha hd)

theorem loses.omit_part (h : P.loses f δ b) {a : Ω → ℝ}
    (ha : ∀ x ∈ P.dom, a x ∈ Set.Icc (0:ℝ) 1) (hc : P.total - P.eval a ≤ δ) :
    |P.eval f - P.eval (fun x => a x * f x)| ≤ b := by
  have hh (x : Ω) (hx : x ∈ P.dom) : 1 - a x ∈ Set.Icc (0:ℝ) 1 :=
    ⟨sub_nonneg.mpr (ha x hx).2,sub_le_self _ (ha x hx).1⟩
  have he : P.eval (fun x => 1 - a x) ≤ δ := by
    rwa [eval_sub,eval_const,one_mul]
  rw [← eval_sub]
  refine (P.abs_eval _).trans (le_trans ?_ (h _ hh he))
  refine P.eval_mono fun x hx => ?_
  rw [← one_sub_mul,abs_mul,abs_of_nonneg (hh x hx).1]

theorem loses.average (Q : Weighted Ξ) (hq : Q.total = 1) {u : Ξ → Ω → ℝ}
    (h : ∀ y ∈ Q.dom, P.loses (u y) δ b) :
    P.loses (fun x => Q.eval (fun y => u y x)) δ b := by
  intro a ha hc
  refine le_trans ?_ (Q.eval_upper hq (fun y hy => h _ hy a ha hc))
  rw [eval_swap]
  refine P.eval_mono fun x hx => ?_
  rw [eval_mul]
  exact mul_le_mul_of_nonneg_left (Q.abs_eval _) (ha _ hx).1

theorem loses.sub {e : ℝ} (h : P.loses f δ b) (h' : P.loses g δ e) :
    P.loses (fun x => f x - g x) δ (b+e) := by
  intro a ha hc
  refine le_trans ?_ (add_le_add (h _ ha hc) (h' _ ha hc))
  rw [← eval_add]
  refine P.eval_mono fun x hx => ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (abs_sub _ _) (ha _ hx).1

end Mott.Weighted
