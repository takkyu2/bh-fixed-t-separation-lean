module

public import Sweep.FourthDefect

/-! # All constraints on a common tail of integer side lengths -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Wind.Scale
set_option synthInstance.maxSize 512



open Atlas Atlas.Stack Mott.Patch Wind.Resolvent Sweep.Chain
open Schedule (Moderate)
variable {e z u g H L m N M κ : ℕ} {ℓ : Layout H}
set_option exponentiation.threshold 4096


open TestSet
variable {Q J k n t d F : ℕ} {R η κ' : ℝ}

open Wind.Twin

def growthFactor (W v C : ℝ) := W^60 * (1 + costV v C + 48018^2 * costV v C) + 1

theorem volume_factor {v C W X Y : ℝ} (hL : 1 ≤ (L:ℝ)) (hy : Y ≤ 1)
    (hh : ((L:ℝ)^2)^2 * X ≤ fourthCost L W (costV v C * ((L:ℝ)^3)^2)
      (48018^2 * (costV v C * ((L:ℝ)^3)^2)) + Y) :
    X ≤ (L:ℝ)^2 * growthFactor W v C := by
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < ((L:ℝ)^2)^2 by positivity)
  refine hh.trans ((add_le_add le_rfl (hy.trans (one_le_pow₀ hL (n := 6)))).trans_eq ?_)
  unfold fourthCost growthFactor
  ring

namespace Parameters
variable (p : Parameters)
variable {a : ℕ} {v C : ℝ}

theorem growth_poly (v C : ℝ) (e : ℕ) :
    Moderate (fun z => growthFactor (p.prepared e z).W v C) := by
  have hs := package_poly (p.traffic_poly e) (p.repair_poly e) (p.samples_poly e)
  exact ((Moderate.power 60 hs).mul (Moderate.const _)).add (Moderate.const 1)

structure ReadyFourth (v C : ℝ) (e a z L : ℕ) : Prop where
  outer : 210*p.g ≤ e
  area : p.fits e z
  fees : p.Space e z
  long : 768 ≤ L
  load : 3840000 ≤ (L:ℝ)^12
  fixed : Catalogue.comparison ≤ (L:ℝ)^12
  exp : Real.exp 1 ≤ (L:ℝ)^12
  mesh : ((p.m+1:ℕ):ℝ) ≤ (L:ℝ)^12
  weeks : p.κ+1 ≤ z
  final : growthFactor (p.prepared e z).W v C ≤ (z:ℝ)^a

theorem ready_fourth (v C : ℝ) :
    ∃ e a, ∀ᶠ L in atTop, ∀ z, L^12 ≤ 2^(z^210) → p.ReadyFourth v C e a z L := by
  obtain ⟨e,he,hf⟩ := p.eventually_fits
  obtain ⟨a,ha⟩ := p.growth_poly v C e
  have hh := (p.space_eventually e).and (hf.and (ha.and (eventually_ge_atTop (p.κ+1))))
  have ht : Tendsto (fun L : ℕ => (L:ℝ)^12) atTop atTop :=
    (tendsto_pow_atTop (by decide : 12 ≠ 0)).comp tendsto_natCast_atTop_atTop
  refine ⟨e,a,?_⟩
  filter_upwards [raise_z hh,eventually_ge_atTop 768,ht.eventually (eventually_ge_atTop 3840000),
    ht.eventually (eventually_ge_atTop Catalogue.comparison),
    ht.eventually (eventually_ge_atTop (Real.exp 1)),
    ht.eventually (eventually_ge_atTop ((p.m+1:ℕ):ℝ))] with L hL h₁ h₂ h₃ h₄ h₅
  intro z hz
  obtain ⟨hp,hf,ha,hκ⟩ := hL _ hz
  exact ⟨he,hf,hp,h₁,h₂,h₃,h₄,h₅,hκ,(le_abs_self _).trans ha⟩


variable {Λ : Layout p.H} (hc : Climb Λ p.g u z L)
include hc

theorem controlled_defect {ε : ℝ} (he : 0 < ε) (hu : ε ≤ 1/1024)
    (hs : p.ReadyFourth v C e a z L) :
    MeshLaw.defect Λ ε L p.m (p.density z) (threshold z) ≤ 1 := by
  obtain ⟨_,_,_,_,_,_,hj⟩ := hs.area
  exact fourth_defect hc rfl hs.load hs.fixed hs.exp hs.mesh (hj.trans (base_small hc)) he hu

end Parameters

end Mott.Wind.Scale
