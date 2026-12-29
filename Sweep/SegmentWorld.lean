module

public import Sweep.SegmentPartial

/-! # Full-volume comparison on all integer tori for the maximal segment defect -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Profile
set_option synthInstance.maxSize 512


open BoxGrid Marked Atlas
variable {L p C k a : ℕ} [NeZero L] {u : Occ (Site L) p} {q : Tip (Site L) p}
  {A B : Weighted (Site L)} {x : Site L} {i : Fin p} {R : ℕ} {η θ : ℝ}

variable {J : ℕ} {b t r : ℝ}
variable (P : MeshLaw (L^3) J (cubicRates L r) b t)
variable {X Y Z : Point} {d c s : ℕ}
open scoped Fin.NatCast


theorem uneven_grid (hs : 0 < s) (hc : 0 < c) (hl : s*c ≤ L) (hh : L ≤ s*(c+1))
    {w : ℝ} (hx : ∀ i : Site c, dist P s 0 (child c 0 i) ≤ w) :
    P.law.eval (fun q => uneven q (boxLaw L s 0)) ≤ 72*w + 210/(c:ℝ) := by
  let _ : NeZero c := ⟨hc.ne'⟩
  let _ : NeZero s := ⟨hs.ne'⟩
  have hv := P.law.eval_mono fun q _ => partial_grid q hs hc hl hh
  rw [Weighted.eval_add,Weighted.eval_mul,Weighted.eval_mul,Weighted.eval_add,
    Weighted.eval_mul,Weighted.eval_sub,mean_stock P (boxLaw_total _ _ _),
    Weighted.const_eval _ P.total,Weighted.const_eval _ P.total,
    P.law.eval_swap] at hv
  have ht := (unif (Site c)).eval_upper (unif_total _) fun i _ => hx i
  unfold dist at ht
  simp only [div_eq_mul_inv] at hv ⊢
  linarith only [ht,hv]

variable {H h : ℕ} {ℓ : Layout H}

theorem uneven_world {z : ℕ} (hz : 0 < z) (hs : ℓ.sideAt h * z ≤ L)
    (hh : h < ℓ.d) (hw : L ≤ 6*ℓ.b * ℓ.sideAt ℓ.d) (X : Point) :
    P.law.eval (fun q => uneven q (boxLaw L (ℓ.sideAt h) X)) ≤
      72*(travelCost ℓ.b * P.law.eval (dispersion ℓ h)) + 210/(z:ℝ) := by
  let s := ℓ.sideAt h
  have hp : 0 < s := ℓ.side_pos _
  have he : z ≤ L/s := (Nat.le_div_iff_mul_le hp).mpr ((Nat.mul_comm _ _).le.trans hs)
  have ht : L ≤ s*(L/s+1) := by
    rw [Nat.mul_add,Nat.mul_one]; have := Nat.div_add_mod L s; have := Nat.mod_lt L hp; omega
  have hv (i : Site (L/s)) : ∀ j, child (L/s) 0 i j ≤ L/(ℓ.sideAt h) := by
    intro j
    simp [child,s]
  have hz' : (0:ℝ) < z := by positivity
  rw [uneven_shift]
  refine (uneven_grid P hp (hz.trans_le he) (Nat.mul_div_le L s) ht
    (fun i => on_grid P hh hw _ (hv i))).trans ?_
  exact add_le_add le_rfl (div_le_div_of_nonneg_left (by norm_num) hz' (Nat.cast_le.mpr he))

theorem uneven_average {z : ℕ} (hz : 0 < z) (hs : ℓ.sideAt h * z ≤ L)
    (hh : h < ℓ.d) (hw : L ≤ 6*ℓ.b * ℓ.sideAt ℓ.d) :
    (P.draw (ℓ.Index h)).eval (fun y => uneven y.1 (ℓ.area L h y.2)) ≤
      72*(travelCost ℓ.b * P.law.eval (dispersion ℓ h)) + 210/(z:ℝ) := by
  rw [MeshLaw.draw,Weighted.paired_eval,Weighted.eval_swap]
  exact (unif _).eval_upper (unif_total _) fun i _ => uneven_world P hz hs hh hw (ℓ.root h i)

end Mott.Profile
