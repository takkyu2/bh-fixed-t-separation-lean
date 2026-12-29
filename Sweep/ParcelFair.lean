module

public import Sweep.ParcelPlan
public import Sweep.SegmentLocal

/-! # One comparison of unrestricted physical profiles under the fair switches -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Profile
set_option synthInstance.maxSize 512


open BoxGrid Marked Atlas
variable {L p C k a : ℕ} [NeZero L] {u : Occ (Site L) p} {q : Tip (Site L) p}
  {A B : Weighted (Site L)} {x : Site L} {i : Fin p} {R : ℕ} {η θ : ℝ}

variable {H m M l N : ℕ} {ℓ : Layout H} {A₀ : Fin m → Point → Prop}
  {D ε : ℝ} {T : Plan}
open Atlas.Stack
open Chime
variable {ι : Type} [DecidableEq ι] [Fintype ι]
  {C₀ S d : ℕ}
  {B₀ B₁ : Stack ι (Fin m) d N M H} {σ : Toss ι → Wiring p}
  {e : Perm (Port d N M)} {P : Finset (Port d N M)} {Z : Fin p ↪ Port d N M}
  [NeZero m]

def unpaid (q : Tip (Site L) p) (C a k R : ℕ) (θ : ℝ) (A B : Weighted (Site L)) :=
  gap q A B - (fare q C a k R θ A + fare q C a k R θ B)

omit [NeZero m] in
theorem offset (u : Occ (Site L) p) (σ : Toss ι → Wiring p) (C a k : ℕ)
    (θ : ℝ) (A : Weighted (Site L)) (T : Plan) (ℓ : Layout H) (A₀ : Fin m → Point → Prop) :
    (fair ι).law.eval (fun c => fare (u,σ c) C a k (T.rad ℓ) θ A) =
    3*(50*((fair ι).law.eval (fun c => strain (u,σ c) C a k θ A) +
      C*(A.eval (bill ℓ T.j T.n A₀ u k) - 3*haze T ℓ A₀ A)) + loss u C A) := by
  rw [show Stack.bill ℓ T.j T.n A₀ u k = fun s => (crowd u (T.rad ℓ) s:ℝ)/k + 3*fog ℓ T.j T.n A₀ (coords s) from rfl]
  simp only [fare,exposure,haze,Weighted.eval_mul,Weighted.eval_add,
    Weighted.const_eval _ (fair ι).total,add_sub_cancel_right]

set_option maxHeartbeats 900000 in
theorem fair_bound (h : Realized B₀ B₁ e ℓ A₀ u σ C₀ S ε P Z)
    (hf : Fit T ℓ m M C k) (hc : 0 < C) (ha : a ≤ k) (θ : ℝ)
    (hA : sparse A T.η) (hB : sparse B T.η) :
    (fair ι).law.eval (fun c => unpaid (u,σ c) C a k (T.rad ℓ) θ A B) ≤
      150*T.base ℓ m M C a ε + 450*C*(haze T ℓ A₀ A + haze T ℓ A₀ B) := by
  have hh := local_focus h hf.scope ha (diff_small hA hB u C) (diff_cap u C A B)
    (diff_limited hA hB hf.paid.tiny u C ℓ) hf.paid
  have hr := (fair ι).law.eval_mono fun c _ => gap_recover hc (u,σ c) A B
  have ht := (fair ι).law.eval_mono fun c _ => motion_bound hc ha (u,σ c) θ A B
  have hw := diff_weather u C k A B T ℓ A₀
  simp only [Weighted.eval_mul,Weighted.eval_add,Weighted.const_eval _ (fair ι).total] at hr
  rw [Weighted.eval_add] at ht
  unfold unpaid Plan.base
  rw [Weighted.eval_sub,Weighted.eval_add,offset u σ C a k θ A T ℓ A₀,offset u σ C a k θ B T ℓ A₀]
  linarith only [hh,hr,ht,hw]

end Mott.Profile
