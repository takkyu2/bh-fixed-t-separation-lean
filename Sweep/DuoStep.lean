module

public import Sweep.Duo

/-! # One score step works simultaneously for all sufficiently large pairs -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Scene.Trial.Duo
set_option synthInstance.maxSize 512


open Patch Spatial Spatial.Bands Viewer
open scoped Fin.NatCast
set_option exponentiation.threshold 250000000000
variable {τ : Type} {d m a p C J L M K n l k h q j t R D o e : ℕ}
  {ε δ η c T ξ σ w s r v g : ℝ} {cal : Calendar τ m d} {i : Axis}

variable [Fintype τ] [DecidableEq τ]


theorem step (cal : Calendar τ m d) (s r w : ℝ) (a p C : ℕ) (v g : ℝ)
    (i : Axis) (hξ : 0 < ξ) (hh : 0 < h) (hc : 0 < c) (hε : 0 < ε) (hd : 0 < δ)
    (hσ : 0 < σ) (hs : limitingRisk J l h δ σ < ε)
    (hb : ∀ L M : ℕ, fineRate J L < ξ/6 → fineRate J M < ξ/6 →
      comparisonRate J l h L M δ c ε < ξ) (o : ℕ) :
    ∃ D, ∀ᶠ z in large cal s r w a,
      grade i J (σ^2) D z - grade i J (σ^2) o z ≤ (σ^2)^2 →
        close p C J v g i ξ z := by
  have hη : 0 < σ^2 := by positivity
  let B := slopeCap (stressLimit J) (σ^2)
  obtain ⟨q,hq⟩ := choose_cube m o w B hη
  obtain ⟨k,hk,hk'⟩ := inner_scale q hσ hs
  let j := 100*2^k
  obtain ⟨t,ht,hj,h₁,h₂⟩ := choose_test a C m j w B hη hε
  let R := 3*j+t^8000+5
  obtain ⟨e,he,he',he''⟩ := choose_film a C m R w h₂
  let D := o + (9*2^k + R + 3*blockSize q)
  have hN : Tendsto size (large cal s r w a) atTop := size_top
  have hL : Tendsto Duo.L (large cal s r w a) atTop := left_top
  have hM : Tendsto Duo.M (large cal s r w a) atTop := right_top
  have h₀ : 0 < ξ/6 := by positivity
  have hu := (risk_zero J k l h q δ σ hL hM).eventually (gt_mem_nhds hk')
  refine ⟨D,?_⟩
  filter_upwards [hN.eventually_ge_atTop (width D),hN.eventually_ge_atTop (t^5000000),
    hN.eventually_ge_atTop (e^100000),hN.eventually_ge_atTop (q^100000),hu,
    ((fineRate_zero J).comp hL).eventually (gt_mem_nhds h₀),
    ((fineRate_zero J).comp hM).eventually (gt_mem_nhds h₀)] with z hD ha hb' hQ hf hL' hM'
  intro hscore hP hQ'
  exact lt_of_le_of_lt
    (score_comparison hP hQ' hh hd (show 0 < cutHeight σ k by unfold cutHeight; positivity)
      hc hη hk (j:=j) le_rfl ht hj h₁ (R:=R) (by unfold R; omega) (by unfold R; omega)
      he he' he'' (Nat.le_add_right _ _) (Nat.le_add_left _ _) hD ha hb' (hq _ hQ) hf.le hscore)
    (hb _ _ hL' hM')

end Mott.Scene.Trial.Duo
