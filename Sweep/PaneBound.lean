module

public import Sweep.PaneBoard

/-! # Divergence bound for a truncated potential times a stationary current -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Spatial
set_option synthInstance.maxSize 512


open Patch
open scoped Fin.NatCast
variable {L b R j k l : ℕ} [NeZero L] [NeZero b]
  {u v : Site L} {c z d : ℝ} {f : Site L → ℝ}

open Scene Scene.Trial Weighted
variable {Ω : Type} {P : Weighted Ω} {J H : Ω → Site L → ℝ} {a : ℕ} [NeZero a]

variable {J' : Ω → Site L → ℝ} {I : ℕ → Ω → Site L → ℝ}


def incoming (A : Axis → Site L → ℝ) (x : Site L) :=
  ∑ i, (A i (behind x i) - A i x)

theorem incoming_bound (hb : b ≤ L) (hu : separation 0 u ≤ 3*b)
    {A : Axis → Site L → ℝ} (h : ∀ i x, separation 0 x ≤ 12*b → |smooth b (A i) x| ≤ c) :
    (areaLaw b u).eval (incoming A) * b ≤ 6*c := by
  unfold incoming
  rw [eval_sum _ univ (fun i x => A i (behind x i) - A i x),sum_mul]
  refine (sum_le_sum fun i _ => back_flux hb hu i (h i)).trans_eq ?_
  rw [sum_const,card_univ,nsmul_eq_mul,show Fintype.card Axis = 3 by decide]
  push_cast
  ring

theorem current_face (hc : 0 ≤ c) (hb : 2^k ≤ L)
    (hi : ∀ l, I (l+1) = widen (2^l) (I l))
    (hp : ∀ l ≤ k, priced P (I l) H (64*2^k) (scaleFee j l c))
    {p : Site L → ℝ} (i : Axis)
    (h : ∀ x, separation 0 x ≤ 16*2^k →
      |f x - productAt P (I 0) H x - (p (ahead x i)-p x)| ≤ z)
    (h₁ : ∀ x, separation 0 x ≤ 16*2^k → |p x| ≤ d*((2^k:ℕ):ℝ))
    (hu : separation 0 u ≤ 12*2^k) :
    |smooth (2^k) f u| ≤ z + 2400*(remaining j 0*c) + 2*d := by
  have h₀ : 1 ≤ 2^k := one_le_pow₀ (by decide)
  refine forward_flux (p:=p) i hb ?_ (pane_series hc hb hi hp hu (Nat.zero_le _)) ?_
  · exact fun x hx => h x ((sep_triangle _ u _).trans (by omega))
  exact fun x hx => h₁ x ((sep_triangle _ u _).trans (by omega))

end Mott.Spatial
