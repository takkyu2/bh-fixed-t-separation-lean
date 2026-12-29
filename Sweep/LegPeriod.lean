module

public import Sweep.LegThermal
public import Sweep.LegSigned

/-! # Uniform comparison for any bounded measurement on the endpoints of a leg -/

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


open Marks


def leg_estimate (L C k b : ℕ) (r β δ : ℝ) :=
  ∀ D m : ℕ, 0 < D → D ≤ L → m ≤ L^2 → ∀ A : Site L → Site L → ℝ, (∀ z w, |A z w| ≤ 1) →
    |signedThermal L r β A m| ≤
      thermalMean L r β (second m) - 2*thermalMean L r β Tip.gramMass +
        exchangeCost L 2 D (contactCost b C δ δ (tail L r β k - tail L r β (L^2)))

set_option maxHeartbeats 2000000 in
theorem leg_budget [NeZero (3*H)] {s' : ℝ}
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
    (hC : 0 < C₀) (hcut : 2*k ≤ L^2) :
    leg_estimate L C₀ k ℓ.b r (beta s' r) δ := by
  intro D a hD hDL ha A hA
  rw [hm'.length]
  have hl : 0 < L := by omega
  have hw : 0 ≤ w := by linarith only [T.mesh.lower]
  let F := to_thermal hl (m+1) r w T.mesh.pos.le hw
  have hlev : ∀ᶠ n : ℕ in atTop, w/(n:ℝ) ≤ 1/(z:ℝ)^1024 :=
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).eventually
      (ge_mem_nhds (by have := hc.realpos; positivity))
  unfold tail
  refine le_of_tendsto_of_tendsto
    (to_signed hl (m+1) r w T.mesh.pos.le hw A a).abs
    (((F (second a)).sub ((F Tip.gramMass).const_mul 2)).add
      ((exchange_continuous L 2 D ℓ.b C₀ δ).continuousAt.tendsto.comp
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
  have hv : z ≤ (ℓ.resize hd).sideAt (204*u) := by
    rw [hc.extent]
    exact (Nat.le_self_pow (by decide : 204 ≠ 0) z).trans (Nat.le_mul_of_pos_left _ ℓ.width)
  have hK' : L^2 ≤ L^3 := Nat.pow_le_pow_right hl (by decide)
  have hh' : Controlled P.law (fun q => q.2) (duration L D)
      (contactCost ℓ.b C₀ δ δ (P.law.eval (fun q => Marked.mass k q.2) -
        P.law.eval (fun q => Marked.mass (L^2) q.2))) :=
    fun hT => mesh_contact P G B' hf hc.pos hc.orbit_room.2 hdx hv hc.orbit_room.1
      hc.wide hL U (by omega) hK' hC (hreg P) hT _
  have hh'' : LegControl P.law A (duration L D)
      (contactCost ℓ.b C₀ δ δ (P.law.eval (fun q => Marked.mass k q.2) -
        P.law.eval (fun q => Marked.mass (L^2) q.2))) :=
    fun hT => sensor_mesh P hA G B' hf hc.pos hc.orbit_room.2 hdx hv hc.orbit_room.1
      hc.wide hL U (by omega) hK' hC (hreg P) hT _
  have hg := signed_mesh P.total hD hDL ha hh' hh'' hA
  rw [observed_signed P,observed P (second_central _),
    observed P (show Central Tip.gramMass from gram_conj),
    observed P (Short.central k _),observed P (Short.central (L^2) _)] at hg
  exact hg

end Mott.Profile
