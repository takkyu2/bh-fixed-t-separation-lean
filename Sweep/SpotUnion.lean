module

public import Sweep.BeamRead

/-! # A finite translated-window estimate for exceptional samples -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Spatial
set_option synthInstance.maxSize 512


open Sweep.Chain Scene Scene.Trial Weighted
open scoped Fin.NatCast
variable {L b k j l R : ℕ} [NeZero L] [NeZero b]
  {T c d e z : ℝ} {u v : Site L} {Ω : Type} {P : Weighted Ω}

variable {A : Ω → Canvas L} {I : Axis → ℕ → Ω → Site L → ℝ}

variable {h : ℕ} {δ ε : ℝ} {r : Site L → ℕ}

open Patch Wind.Resolvent
variable {M : ℕ} [NeZero M] {H : Ω → Site L → ℕ} {f : Ω → Site L → ℝ}


def exceed (f : Ω → Site L → ℝ) (R : ℕ) (d : ℝ) (u : Site L) (x : Ω) :=
  ∃ v, separation u v ≤ R ∧ d < f x v

omit [NeZero M] in
theorem near_union (P : Weighted Ω) (R : ℕ) (d : ℝ) (f : Ω → Site L → ℝ) (u : Site L) :
    P.event (exceed f R d u) ≤
      ∑ v ∈ Tags.ball (0:Site L) R, P.event fun x => d < f x (u+v) := by
  refine P.event_union _ (fun v x => d < f x (u+v)) ?_
  rintro x _ ⟨w,hw,he⟩
  exact ⟨w-u,Tags.mem_ball.mpr ((off_distance _ _).trans_le hw),by rwa [add_sub_cancel]⟩

omit [NeZero M] in
theorem across (hw : width R ≤ L) (hd : 0 < d) (hc : 0 ≤ c)
    (hf : ∀ x ∈ P.dom, ∀ v, 0 ≤ f x v)
    (he : ∀ v, separation 0 v ≤ R →
      (areaLaw M v).eval (fun w => P.eval (fun x => f x w)) ≤ c) :
    (areaLaw M (0:Site L)).eval (fun u => P.event (exceed f R d u)) ≤
      (width R:ℝ)^3 * (c/d) := by
  let S := Tags.ball (0:Site L) R
  refine ((areaLaw M (0:Site L)).eval_mono (fun u _ => near_union P R d f u)).trans ?_
  rw [eval_sum _ S (fun v u => P.event fun x => d < f x (u+v))]
  refine (sum_le_sum (g:=fun _ => c/d) ?_).trans ?_
  · intro v hv
    rw [le_div_iff₀ hd,mul_comm,← eval_mul]
    refine ((areaLaw M (0:Site L)).eval_mono (g:=fun u => P.eval (fun x => f x (u+v)))
      fun u _ => P.markov (fun x hx => hf x hx _) (fun _ _ hx => hx.le)).trans ?_
    rw [area_slide M (fun w => P.eval (fun x => f x w)),zero_add]
    exact he v (Tags.mem_ball.mp hv)
  rw [sum_const,nsmul_eq_mul,← Nat.cast_pow]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (packed_sites hw _)) (by positivity)

theorem area_tame (hb : M ≤ L) (hu : separation 0 u ≤ 3*M)
    (he : ∀ v, separation 0 v ≤ 9*M → P.eval (fun x => f x v) ≤ c) :
    (areaLaw M u).eval (fun v => P.eval (fun x => f x v)) ≤ c :=
  eval_upper _ (area_total _) fun v hv =>
    he _ ((sep_triangle _ u _).trans ((Nat.add_le_add hu (area_support hb hv)).trans (by omega)))

end Mott.Spatial
