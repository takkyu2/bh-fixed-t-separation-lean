module

public import Sweep.TicketThermal
public import Sweep.TailBound

/-! # The split-merge bound in continuous time at a fixed coupling -/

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

variable {C₀ l : ℕ} {b₀ δ Z : ℝ}

def fitsCubes (L : ℕ) (ℓ : Layout H) (l m : ℕ) (r δ Z : ℝ) :=
  ∃ u : ℝ, 0 < u ∧ ∀ (J : ℕ) (t : ℝ), 0 < t → t ≤ u → 1 ≤ t*J →
    Nonempty (Room (Fintype.card (ℓ.Index l)) (L^3) J (6*ℓ.sideAt l) (ℓ.sideAt l^3)
      (L^2) (2*m) t r Z δ)

def thermal_bound (L C₀ k : ℕ) (r β c b δ Z : ℝ) :=
  2*b*thermalMean L r β Tip.gramMass ≤
    budget (L^3) C₀ (L^2) c b δ Z δ (tail L r β k) (tail L r β (L^2))
      (thermalMean L r β (fun σ => |mass k σ - b|))

set_option maxHeartbeats 2000000 in
theorem prior_budget [NeZero (3*H)] {s' : ℝ}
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
    (hf : fitsCubes L (ℓ.resize hd) (204*u₀) k r δ Z)
    (hdx : 1/(z₀:ℝ) ≤ δ) (hZ : 0 < Z) (hb' : 0 ≤ b₀) (hC : 0 < C₀)
    (hcut : 2*k ≤ L^2) :
    thermal_bound L C₀ k r (beta s' r) (coverCost ℓ.b) b₀ δ Z := by
  rw [hm'.length]
  have hl : 0 < L := by omega
  have hw : 0 ≤ w := by linarith only [T.mesh.lower]
  obtain ⟨t₀,ht₀,hfit⟩ := hf
  let F := to_thermal hl (m+1) r w T.mesh.pos.le hw
  have hlev : ∀ᶠ n : ℕ in atTop, w/(n:ℝ) ≤ t₀ :=
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).eventually (ge_mem_nhds ht₀)
  unfold thermal_bound tail
  refine le_of_tendsto_of_tendsto
    ((F Tip.gramMass).const_mul (2*b₀))
    (budget_limit (F (mass k)) (F (mass (L^2))) (F (fun σ => |mass k σ - b₀|))
      (L^3) C₀ (L^2) (coverCost ℓ.b) b₀ δ Z δ) ?_
  filter_upwards [eventually_ge_atTop 2048,eventually_ge_atTop (m+1),hlev] with n hn hm ht
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  obtain ⟨h',P,hP⟩ := project_uniform hm' hL n
  have hK : 2 ≤ L^3 := by have := Nat.pow_le_pow_left hL 3; omega
  have hcost : 0 ≤ Wind.price L :=
    mul_nonneg (mul_pos zero_lt_two Catalogue.comparison_pos).le (sq_nonneg _)
  have ht' := (hc.time_fits (hκ.trans hz)).trans
    (Nat.pow_le_pow_right (ℓ.resize hd).base_pos hc.short_rings.height)
  let B' := StackPanel.actual P le_rfl hP hcost T E (timing_size T ho) ht' hK hL hn (by omega)
    garden hzone ho hext hrows hh he hs hb
  obtain ⟨U⟩ := hfit _ _ P.positive ht P.span
  have hu : rapid P (ℓ.resize hd) (204*u₀) (L^2) δ :=
    fun i j => (prior_fast P B' h₀ e₀ hc e hz hκ i j).trans hdx
  have hg := mesh_bound P (prior_cut h₀ hc hz) hzone hL U hZ hcut hu hC hc.mass hb'
  have ha : Central (fun σ : Wiring (L^3) => |mass k σ - b₀|) :=
    fun τ σ => congrArg (fun z => |z-b₀|) (Short.central k (L^3) τ σ)
  rw [observed P (show Central Tip.gramMass from gram_conj),
    observed P (Short.central k _),observed P (Short.central (L^2) _),observed P ha] at hg
  exact hg

end Mott.Marked
