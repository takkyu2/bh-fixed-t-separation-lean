module

public import Sweep.PriorPanel

/-! # Remove the mesh for fixed thresholds and fixed physical parameters -/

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


variable {z₀ u₀ L₀ p k m₀ m₁ : ℕ} {hd : 210*g*u ≤ m₁} {hd₀ : 210*g*u₀ ≤ m₀}

set_option maxHeartbeats 1400000 in
theorem prior_tail [NeZero (3*H)] {s' : ℝ}
    (T : Timing s r q V Q b d l₀ w) (E : Weeks κ l₀ m) (hm' : MeshSize s' r w m)
    (hL : 3 ≤ L) (garden : Garden H L) (hzone : (ℓ.resize hd).zoned L)
    (ho : Outlook (ℓ.resize hd) M R b k₀ j V θ q ε)
    (hext : extraTest (ℓ.resize hd) M R b k₀ j θ q)
    (hrows : 2*(C+S) ≤ M) 
    (hh : options M H ℓ.B ℓ.K * ε^(ℓ.K/2) ≤ ε^32768)
    (he : (M+1)*(N+1) = Q*b) (hs : Sheet (ℓ.resize hd) N M R b k₀ j C S θ ε)
    (hb : Costs (ℓ.resize hd) M C S ε)
    (h₀ : Climb (ℓ.resize hd₀) g u₀ z₀ L₀)
    (e₀ : ClimbExtra (ℓ.resize hd₀) 0 M z₀ (2*Catalogue.comparison) ε r)
    (hc : Climb (ℓ.resize hd) g u z L)
    (e : ClimbExtra (ℓ.resize hd) 0 M z (2*Catalogue.comparison) ε r)
    (hz : z₀ ≤ z) (hκ : κ+1 ≤ z₀)
    (hp : 0 < p) (hp' : p ≤ z) (hk : 0 < k) (hk' : k^p*L ≤ (L^3)^p) :
    tail L r (beta s' r) (z₀^600) - tail L r (beta s' r) k ≤ 1/(z₀:ℝ) := by
  rw [hm'.length]
  have hl : 0 < L := by omega
  have hw : 0 ≤ w := by linarith only [T.mesh.lower]
  refine le_of_tendsto_of_tendsto
    ((mesh_tail hl (m+1) (z₀^600) r 0 w T.mesh.pos.le hw).sub
      (mesh_tail hl (m+1) k r 0 w T.mesh.pos.le hw)) tendsto_const_nhds ?_
  filter_upwards [eventually_ge_atTop 2048,eventually_ge_atTop (m+1)] with n hn hm
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  obtain ⟨h',P,hP⟩ := project_uniform hm' hL n
  have hK : 2 ≤ L^3 := by have := Nat.pow_le_pow_left hL 3; omega
  have hcost : 0 ≤ Wind.price L :=
    mul_nonneg (mul_pos zero_lt_two Catalogue.comparison_pos).le (sq_nonneg _)
  have ht' := (hc.time_fits (hκ.trans hz)).trans
    (Nat.pow_le_pow_right (ℓ.resize hd).base_pos hc.short_rings.height)
  let B' := StackPanel.actual P le_rfl hP hcost T E (timing_size T ho) ht' hK hL hn (by omega)
    garden hzone ho hext hrows hh he hs hb
  have hg := prior_panel P B' h₀ e₀ hc e hz hκ hp hp' hk hk'
  rw [adjust] at hg
  exact hg

end Mott.Marked

