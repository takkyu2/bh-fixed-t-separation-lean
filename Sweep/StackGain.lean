module

public import Sweep.DenseCuts
public import Sweep.StripScale
public import Mott.Extent

/-! # A volume-independent two-label bound from the two panels at one temperature -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott.Marked
set_option synthInstance.maxSize 512

open BoxGrid Chime Atlas Wind

variable {L J n m H M N C S g u z R b d k₀ j V Q κ l₀ : ℕ} {ℓ : Layout H}
    {h t r w s ε θ q : ℝ}

variable [NeZero L]
set_option exponentiation.threshold 4096

theorem stack_gain (P : MeshLaw (L^3) J (cubicRates L r) h t)
    (B : StripPanel ℓ N M C S ε (Wind.price L) P.law)
    (B' : StackPanel ℓ κ N M C S ε (Wind.price L) P.law)
    (hL : 3 ≤ L) (hw : 2048*ℓ.B ≤ H) (hκ : κ+1 ≤ z)
    (hc : Climb ℓ g u z L) (e : ClimbExtra ℓ 0 M z (2*Catalogue.comparison) ε r)
    (ht : t ≤ 1/(z:ℝ)^1024) :
    (Atlas.share H M (coverCost ℓ.b))^2 ≤ P.law.eval (fun q => pair q.2) + 1/((L^3:ℕ):ℝ) := by
  have hp := hc.realpos
  obtain ⟨t₁,t₂,⟨he⟩,h₁,h₂,hr⟩ := (hc.dense_cuts e).select P.total hc.funding (hc.insert e)
    P.positive ht P.span (by positivity) hc.normalized_error
  obtain ⟨hr₁,hr₂⟩ := hc.pay_copies hκ hr
  exact B.joint_gain P B' hL (coverCost_pos ℓ.base_pos) hc.mass (hc.joint_quality e hw hκ)
    he (by positivity) hc.variation hc.coarse h₁ h₂ hr₁ hr₂

theorem timing_size (T : Timing s r q V Q b d l₀ w) (ho : Outlook ℓ M R b k₀ j V θ q ε) :
    2*H ≤ l₀+1 := by
  have hH := ℓ.width
  have ht : 3*H ≤ (3*H)^3 := by
    simpa using Nat.pow_le_pow_right (show 0 < 3*H by omega) (show 1 ≤ 3 by decide)
  have := ho.edges; have := T.blocks.width; omega

set_option maxHeartbeats 900000 in
theorem stack_lower [NeZero (3*H)] {s' : ℝ}
    (T : Timing s r q V Q b d l₀ w) (E : Weeks κ l₀ m) (hm' : MeshSize s' r w m)
    (hL : 3 ≤ L) (garden : Garden H L) (hz : ℓ.zoned L)
    (ho : Outlook ℓ M R b k₀ j V θ q ε)
    (hext : extraTest ℓ M R b k₀ j θ q)
    (hrows : 2*(C+S) ≤ M) (hw : 2048*ℓ.B ≤ H)
    (hh : options M H ℓ.B ℓ.K * ε^(ℓ.K/2) ≤ ε^32768)
    (he : (M+1)*(N+1) = Q*b) (hs : Sheet ℓ N M R b k₀ j C S θ ε)
    (hb : Costs ℓ M C S ε) (hκ : κ+1 ≤ z)
    (hc : Climb ℓ g u z L) (e : ClimbExtra ℓ 0 M z (2*Catalogue.comparison) ε r) :
    (Atlas.share H M (coverCost ℓ.b))^2 ≤ P₂ L r (beta s' r) + 1/((L^3:ℕ):ℝ) := by
  rw [hm'.length]
  refine mesh_pair_lower (h := 0) hL T.mesh.pos.le (by linarith only [T.mesh.lower]) ?_
  filter_upwards [eventually_ge_atTop 2048,eventually_ge_atTop (m+1),
    step_small w (hc.insert e).time] with n hn hm ht
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  obtain ⟨h',P,hP⟩ := project_uniform hm' hL n
  have hK : 2 ≤ L^3 := by have := Nat.pow_le_pow_left hL 3; omega
  have hp : 0 ≤ Wind.price L := mul_nonneg (mul_pos zero_lt_two Catalogue.comparison_pos).le (sq_nonneg _)
  have ht' := (hc.time_fits hκ).trans (Nat.pow_le_pow_right ℓ.base_pos hc.short_rings.height)
  let B := StripPanel.actual P le_rfl hP hp T E.lower hK hL hn (by omega)
    garden hz ho hext hrows hh he hs hb
  let B' := StackPanel.actual P le_rfl hP hp T E (timing_size T ho) ht' hK hL hn (by omega)
    garden hz ho hext hrows hh he hs hb
  have hg := stack_gain P B B' hL hw hκ hc e ht
  rw [P.center_pair] at hg
  exact hg

end Mott.Marked
