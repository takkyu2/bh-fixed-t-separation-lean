module

public import Sweep.CloseProbe
public import Sweep.DiluteMismatch

/-! # Finite-box estimates for local observations at a fixed mesh -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott
set_option synthInstance.maxSize 512

open Catalogue
variable {S : Type} [Fintype S] [DecidableEq S] {K n m : ℕ} [NeZero K]
  {B : Matrix S S ℝ} {t h h' : ℝ} {G : Vicinity S}
  {p : Film S K n m} {D : Finset (Cell S m)} {x : Cell S m} {r : Cell S m → ℝ}
  {R ε : ℝ}

variable {T : Finset (Cell S m)} {f : Finset (Film S K n m) → ℝ} {j : ℝ}

namespace Dilute
variable (H : Dilute G K n m B t) (hh : |h| ≤ 1/8) (hk : |h'| ≤ 1/8)
    (hr : (catalog G K n m).Profile r) (hr' : ∀ x, 0 ≤ r x)
    (hd : ∀ x, r x ≤ R → x ∈ D)
    (hδ : elapsed n m t * |h-h'| ≤ ε) (he : Real.exp (-R) ≤ ε)
    (hj : 0 ≤ j) (ht : Close.anchored r j T) (hf : (catalog G K n m).Local T f)
include H hh hk hr hr' hd hδ he hj ht hf

theorem local_approx {a : ℤ → ℝ} (ha : ∀ k, 0 ≤ a k)
    (hc : ∀ k, |(catalog G K n m).read (closedW B h t) excess a ∅ k (fun _ => 1) - 1| ≤ ε*qcost k) (k : ℤ) :
    |(catalog G K n m).read (closedW B h t) excess a ∅ k f - (catalog G K n m).localMean (closedW B h' t) D f| ≤
      ε*2^T.card * (qcost k * Real.exp j) := by
  let w' := (catalog G K n m).confine D (closedW B h' t)
  have hw : ∀ p, 0 ≤ w' p := (catalog G K n m).confine_nonneg (H.nonneg _) _
  have h₀ : (catalog G K n m).Close (closedW B h t) w' excess a ((catalog G K n m).freeLevel w') r ε :=
    ⟨H.nonneg _,hw,H.shielded hh hk _,ha,fun _ => (inv_pos.mpr ((catalog G K n m).partition_pos hw _)).le,
      (catalog G K n m).free_unit hw _,(Real.exp_pos _).le.trans he,hc,hr,fun _ hp _ hx =>
        H.mismatch _ _ hr hr' hd hδ he hp hx⟩
  have hu := h₀.local_bound k hj ht hf
  rw [gap,(catalog G K n m).read_free,(catalog G K n m).confine_mean] at hu
  exact hu

theorem local_grand :
    |(catalog G K n m).localMean (closedW B h t) univ f - (catalog G K n m).localMean (closedW B h' t) D f| ≤
      ε*2^T.card * Real.exp j := by
  have hu := H.local_approx hh hk hr hr' hd hδ he hj ht hf
    (a := (catalog G K n m).freeLevel (closedW B h t)) (fun _ => (inv_pos.mpr
      ((catalog G K n m).partition_pos (H.nonneg h) univ)).le) (fun k => by
        rw [(catalog G K n m).free_unit (H.nonneg _),sub_self,abs_zero]
        exact mul_nonneg ((Real.exp_pos _).le.trans he) (qcost_pos _).le) 0
  simpa [read_free,qcost] using hu

theorem local_fixed
    (hz : (catalog G K n m).mean (closedW B h t) (fun p => (excess p : ℝ)) univ = 0)
    {v u : ℝ} (hv : largeEnough m (elapsed n m t) v) (hv' : v^2 = Fintype.card S)
    (hu : 0 < u) (hu' : u^2 = v)
    (hb : Weighted.slopeCost (comparisonScale m (elapsed n m t)) / u ≤ ε)
    (k : ℤ) :
    |(catalog G K n m).marked (closedW B h t) excess k f - (catalog G K n m).localMean (closedW B h' t) D f| ≤
      ε*2^T.card * (qcost k * Real.exp j) := by
  obtain ⟨X,Y,a,ha⟩ := H.regular hh hz (zero_lt_one.trans_le hv.1) hv'
  rw [← (catalog G K n m).read_fixed]
  refine H.local_approx hh hk hr hr' hd hδ he hj ht hf ((catalog G K n m).fixed_nonneg (H.nonneg _) _) ?_ k
  intro l
  exact ((catalog G K n m).fixed_close (H.nonneg _) ha hv.2 hv.1 hu hu' l).trans
    (mul_le_mul hb (le_add_of_nonneg_left zero_le_one) (abs_nonneg _) ((Real.exp_pos _).le.trans he))

end Dilute
end Mott

