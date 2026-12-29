module

public import Sweep.ReserveArea

/-! # Local canonical to grand canonical comparison on up to half the spatial sites -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott
set_option synthInstance.maxSize 512

open Catalogue
variable {S : Type} [Fintype S] [DecidableEq S] {K n m : ℕ} [NeZero K]
  {B : Matrix S S ℝ} {t h h' : ℝ} {G : Vicinity S} {v : ℝ}
  {T : Finset (Cell S m)} {f : Finset (Film S K n m) → ℝ}
  {R : Finset (Film S K n m)}

def reserveCost (m : ℕ) (β : ℝ) :=
  let b := comparisonScale m β
  2 * (2*b)^3 * Weighted.centralCost b ^ 2

theorem reserveCost_pos (m : ℕ) (β : ℝ) : 0 < reserveCost m β := by
  have hb := zero_lt_one.trans_le (scale_one m β)
  have hc := Weighted.centralCost_pos (scale_one m β)
  unfold reserveCost
  dsimp
  positivity

theorem Dilute.reserve_estimate (H : Dilute G K n m B t) (hh : |h| ≤ 1/8)
    (hz : (catalog G K n m).mean (closedW B h t) (fun p => (excess p : ℝ)) univ = 0)
    (hv : largeEnough m (elapsed n m t) v) (hv' : v^2 = Fintype.card S)
    (hT : 2 * #(T.image Prod.snd) ≤ Fintype.card S)
    (hf : (catalog G K n m).protectedOn univ (awayHoles K n T) f) (k : ℤ) :
    ((catalog G K n m).marked (closedW B h t) excess k f)^2 ≤
      reserveCost m (elapsed n m t) *
        (catalog G K n m).localMean (closedW B h t) univ (fun A => f A ^ 2) := by
  have hv₀ := zero_lt_one.trans_le hv.1
  obtain ⟨X,Y,a,he⟩ := H.regular hh hz hv₀ hv'
  have hr := H.reserve_regular hh hz hv₀ hv' (away_sub T) (away_card K n hT)
  refine hf.compare (H.nonneg h) ((away_sub T).trans (defects_sub G (by simp))) ?_
    hr (he.lower hv.2 hv.1) k
  intro p hp
  rw [defect_charge (away_sub T hp)]
  simp

theorem Dilute.reserve_local (H : Dilute G K n m B t) (hh : |h| ≤ 1/8)
    (hz : (catalog G K n m).mean (closedW B h t) (fun p => (excess p : ℝ)) univ = 0)
    (hv : largeEnough m (elapsed n m t) v) (hv' : v^2 = Fintype.card S)
    (hT : 2 * #(T.image Prod.snd) ≤ Fintype.card S)
    (hf : (catalog G K n m).Local T f) (k : ℤ) :
    ((catalog G K n m).marked (closedW B h t) excess k f)^2 ≤
      reserveCost m (elapsed n m t) *
        (catalog G K n m).localMean (closedW B h t) univ f := by
  have hw := H.nonneg h
  refine (H.reserve_estimate hh hz hv hv' hT (hf.protectedOn (away_support G T)) k).trans ?_
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    ((catalog G K n m).massOn_le hw (fun A _ => by nlinarith only [(hf.1 A).1,(hf.1 A).2]))
    ((catalog G K n m).partition_pos hw _).le) (reserveCost_pos _ _).le

end Mott
