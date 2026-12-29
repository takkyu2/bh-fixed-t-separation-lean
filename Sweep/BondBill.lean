module

public import Sweep.BaseFilm
public import Sweep.BondLimit

/-! # An unconditional finite-volume reduction to the explicit failure probability -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Wind.Resolvent
set_option synthInstance.maxSize 512

variable {τ : Type} {L K n m p d Q J N M t : ℕ} {r w h ε R : ℝ}

open Sweep.Current Sweep.Bose


open Full

variable {v g : ℝ} [NeZero L]

theorem bond_estimate (hL : 3 ≤ L) (hp : L^3 ≤ K) (m : ℕ)
    (hv : 0 < v) (hg : 0 < g) :
    ∀ᶠ n in atTop, (bondLaw L K n m (inv_nonneg.mpr hg.le) (stepTime m hv hg)).eval
      (bondMass hp) ≤ 48018 * (3 * v * (L:ℝ)^3) := by
  have hf (k : Site L) (e : Bool) (x : Site L) : |modeTest k e x| ≤ 1 := by
    rw [← norm_wave x k]
    cases e
    · exact Complex.abs_im_le_norm _
    exact Complex.abs_re_le_norm _
  have hh : ∀ᶠ n in atTop, ∀ i k e,
      meshSignal hp n m (inv_nonneg.mpr hg.le) (stepTime m hv hg) i (modeTest k e) ≤
        3 * v * (L:ℝ)^3 :=
    eventually_all.mpr fun i => eventually_all.mpr fun k => eventually_all.mpr fun e =>
      signal_estimate hL hp m hv hg i _ (hf k e)
  filter_upwards [hh] with n hn
  unfold bondMass
  rw [scan_eval]
  exact le_trans (scan_mono (H := fun _ _ _ => 3 * v * (L:ℝ)^3) hn)
    (scan_const L 0 (by positivity))

variable [NeZero K] [Fintype τ] [DecidableEq τ]

def meshLoss (cal : Calendar τ m d) (hL : 3 ≤ L) (hk : 2 ≤ K) (hp : L^3 ≤ K)
    (n : ℕ) (hr : 0 ≤ r) (hw : 0 ≤ w) (he : 0 < ε) (hu : ε ≤ 1/2) (Q M : ℕ) :=
  (bondLaw L K n m hr hw).eval fun z =>
    if hz : canonW (L^3) (cubicRates L r) 0 (w/((n+1:ℕ):ℝ)) z ≠ 0 then
      filmLoss (registerFilm cal hk hL hp hz) he hu Q M
    else 0

theorem mesh_bill (cal : Calendar τ m d) (hL : 3 ≤ L) (hk : 2 ≤ K) (hp : L^3 ≤ K)
    (n : ℕ) (hr : 0 ≤ r) (hw : 0 ≤ w) (he : 0 < ε) (hu : ε ≤ 1/2)
    (hs : sizing L Q J N M t R) (ht : (bondLaw L K n m hr hw).total = 1) (i : Axis) :
    (L:ℝ)^2 * meshI L K hp n m 0 hr hw i ≤
      invoice Q J N M t L R ε (meshSignal hp n m hr hw i (fun _ => 1))
        ((bondLaw L K n m hr hw).eval (bondMass hp)) (meshLoss cal hL hk hp n hr hw he hu Q M) := by
  rw [meshI,actual,Weighted.joint_eval,← Weighted.eval_mul,meshSignal,meshLoss,
    ← invoice_eval _ ht]
  refine Weighted.eval_mono _ fun z hz => ?_
  have ht : canonW (L^3) (cubicRates L r) 0 (w/((n+1:ℕ):ℝ)) z ≠ 0 := (mem_filter.mp hz).2
  rw [dite_eq_left ht,Weighted.positive_eval]
  exact film_bill (registerFilm cal hk hL hp ht) he hu hs i

def budgetBill (Q J N M t L : ℕ) (R ε v E : ℝ) :=
  invoice Q J N M t L R ε (3*v*(L:ℝ)^3) (48018*(3*v*(L:ℝ)^3)) E

theorem actual_bill_eventually (cal : Calendar τ m d) (hL : 3 ≤ L) (hk : 2 ≤ K)
    (hp : L^3 ≤ K) (hv : 0 < v) (hg : 0 < g) (he : 0 < ε) (hu : ε ≤ 1/2)
    (hs : sizing L Q J N M t R) (i : Axis) (a : ℝ) (ha : a < (L:ℝ)^2 * Sweep.I v g i L) :
    ∀ᶠ n in atTop, a < budgetBill Q J N M t L R ε v
      (meshLoss cal hL hk hp n (inv_nonneg.mpr hg.le) (stepTime m hv hg) he hu Q M) := by
  have hr := inv_nonneg.mpr hg.le
  have hw := stepTime m hv hg
  have h := (meshI_limit hL hp m 0 hr hw i).const_mul ((L:ℝ)^2)
  rw [mul_div_cancel₀ _ (by positivity : ((m+1:ℕ):ℝ) ≠ 0),← Sweep.I_eq v hg] at h
  filter_upwards [h.eventually (lt_mem_nhds ha),law_total hL hp m hr hw,
    signal_estimate hL hp m hv hg i (fun _ => 1) (fun _ => by simp),bond_estimate hL hp m hv hg]
    with n hn ht hx hy
  exact lt_of_lt_of_le hn ((mesh_bill cal hL hk hp n hr hw he hu hs ht i).trans
    (invoice_mono _ _ _ _ _ _ _ he.le hx hy le_rfl))

end Mott.Wind.Resolvent
