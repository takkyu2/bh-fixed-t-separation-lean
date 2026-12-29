module

public import Sweep.PinRegular
public import Sweep.ParcelThreshold
public import Sweep.TicketPeriod

/-! # Lower comparison on the exact canonical semigroup -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Profile
set_option synthInstance.maxSize 512

open BoxGrid Chime Atlas Wind Marked

variable {L J n m H M N C S g u z R b d k₀ j V Q κ l₀ : ℕ} {ℓ : Layout H}
    {h t r w s ε θ q : ℝ}

variable [NeZero L]
set_option exponentiation.threshold 4096


variable {z₀ u₀ L₀ p k m₀ m₁ : ℕ} {hd : 210*g*u ≤ m₁} {hd₀ : 210*g*u₀ ≤ m₀}

variable {C₀ l : ℕ} {b₀ δ Z : ℝ}


def thermal_lower (L C k b : ℕ) (r β y δ : ℝ) :=
  2*y*tail L r β (L^2) - y^2 ≤
    2*thermalMean L r β Tip.gramMass +
      totalFee b C y δ δ (tail L r β k - tail L r β (L^2))

theorem fee_continuous (b C : ℕ) (y δ : ℝ) :
    Continuous (totalFee b C y δ δ) := by
  change Continuous (fun x => totalFee b C y δ δ x)
  unfold totalFee invoice outlay
  fun_prop

set_option maxHeartbeats 2000000 in
theorem parcel_budget [NeZero (3*H)] {s' : ℝ}
    (T : Timing s r q V Q b d l₀ w) (E : Weeks κ l₀ m) (hm' : MeshSize s' r w m)
    (hL : 3 ≤ L) (garden : Garden H L) (hzone : (ℓ.resize hd).zoned L)
    (ho : Outlook (ℓ.resize hd) M R b k₀ j V θ q ε)
    (hext : extraTest (ℓ.resize hd) M R b k₀ j θ q)
    (hrows : 2*(C+S) ≤ M) 
    (hh : options M H ℓ.B ℓ.K * ε^(ℓ.K/2) ≤ ε^32768)
    (he : (M+1)*(N+1) = Q*b) (hs : Sheet (ℓ.resize hd) N M R b k₀ j C S θ ε)
    (hb : Costs (ℓ.resize hd) M C S ε)
    (hc : Climb (ℓ.resize hd) g u z L)
    (e : ClimbExtra (ℓ.resize hd) 0 M z (2*Catalogue.comparison) ε r)
    (hκ : κ+1 ≤ z) (hk : k ≤ z) (hdx : 1/(z:ℝ) ≤ δ)
    (G : Route (ℓ.resize hd) (204*u) (κ+1) M C₀ (L^2) ε)
    (hf : Affordable G k (Wind.price L) δ δ)
    (hreg : ∀ {n : ℕ} {a : ℝ} (P : MeshLaw (L^3) ((n+1)*(m+1))
      (cubicRates L r) a (w/((n+1:ℕ):ℝ))),
      regular P.law (ℓ.resize hd) (204*u) k (P.law.eval (fun q => Marked.mass k q.2)) δ)
    (hb' : 0 ≤ b₀) (hC : 0 < C₀) (hcut : 2*k ≤ L^2) :
    thermal_lower L C₀ k ℓ.b r (beta s' r) b₀ δ := by
  rw [hm'.length]
  have hl : 0 < L := by omega
  have hw : 0 ≤ w := by linarith only [T.mesh.lower]
  let F := to_thermal hl (m+1) r w T.mesh.pos.le hw
  have hlev : ∀ᶠ n : ℕ in atTop, w/(n:ℝ) ≤ 1/(z:ℝ)^1024 :=
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).eventually
      (ge_mem_nhds (by have := hc.realpos; positivity))
  unfold thermal_lower tail
  refine le_of_tendsto_of_tendsto
    (((F (Marked.mass (L^2))).const_mul (2*b₀)).sub_const _)
    (((F Tip.gramMass).const_mul 2).add ((fee_continuous ℓ.b C₀ b₀ δ).continuousAt.tendsto.comp
      ((F (Marked.mass k)).sub (F (Marked.mass (L^2)))))) ?_
  filter_upwards [eventually_ge_atTop 2048,eventually_ge_atTop (m+1),hlev] with n hn hm ht
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  obtain ⟨h',P,hP⟩ := project_uniform hm' hL n
  have hK : 2 ≤ L^3 := by have := Nat.pow_le_pow_left hL 3; omega
  have hcost : 0 ≤ Wind.price L :=
    mul_nonneg (mul_pos zero_lt_two Catalogue.comparison_pos).le (sq_nonneg _)
  have ht' := (hc.time_fits hκ).trans
    (Nat.pow_le_pow_right (ℓ.resize hd).base_pos hc.short_rings.height)
  let B' := StackPanel.actual P le_rfl hP hcost T E (timing_size T ho) ht' hK hL hn (by omega)
    garden hzone ho hext hrows hh he hs hb
  obtain ⟨U⟩ := hc.small_room e P.positive ht P.span hk hdx
  have hu : rapid P (ℓ.resize hd) (204*u) (L^2) δ :=
    fun i j => (prior_fast P B' hc e hc e le_rfl hκ i j).trans hdx
  have hg := mesh_lower P G B' hf hc.pos hc.orbit_room.2 hdx hc.orbit_room.1
    hc.wide hL U hcut hu hC hb' (hreg P)
  rw [observed P (show Central Tip.gramMass from gram_conj),
    observed P (Short.central k _),observed P (Short.central (L^2) _)] at hg
  exact hg

end Mott.Profile
