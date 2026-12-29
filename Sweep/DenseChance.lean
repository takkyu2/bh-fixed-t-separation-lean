module

public import Sweep.DenseProb
public import Sweep.JointBox

/-! # A uniform success probability with a simultaneous length constraint -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott.Wind
set_option synthInstance.maxSize 512

open BoxGrid Chime Atlas
variable {L H K p d n m N M R b a k₀ j C S : ℕ} {θ ε : ℝ}
variable {τ : Type} [NeZero L] {X Z x : Point} {i : Axis} {g : Garden H L}
  {s₁ t δ : Site L} {ℓ : Layout H} {A : Point → Prop}

open Filter
variable [NeZero K] [NeZero (3*H)] [NeZero p]
  {Q V : ℕ} {s q D r h w γ ζ : ℝ}
  {u₀ g₀ z₀ m₀ t₀ : ℕ} {rates loss : ℕ → ℝ} {copies : ℕ → ℕ}



variable {κ l₀ : ℕ}

open Plots

theorem dense_rate (ρ : ℝ) (P : MeshLaw p ((n+1)*(m+1)) (cubicRates L r) h (w/((n+1:ℕ):ℝ)))
    (hp : p ≤ K) (hv : P.Projected K (D*(L:ℝ)^2))
    (T : Timing s r q V Q b d l₀ w) (E : Weeks κ l₀ m) (hk : 2 ≤ K) (hL : 3 ≤ L)
    (hn : 2048 ≤ n+1) (hm : m ≤ n)
    (garden : Garden H L) (hz : ℓ.zoned L)
    (hu : Outlook ℓ M R b k₀ j V θ q ε) (hext : extraTest ℓ M R b k₀ j θ q)
    (he : (M+1)*(N+1) = Q*b) (hs : Sheet ℓ N M R b k₀ j C S θ ε)
    (hc : Climb ℓ g₀ u₀ z₀ L) {N' : ℕ} {r' : ℝ} (hx : ClimbExtra ℓ N' M z₀ D ε r')
    (e : CircuitPlan ℓ M C S t₀ m₀ u₀ ε ζ rates loss copies)
    (b' : Fin (κ+1)) (i : Axis) :
    P.law.eval (uniformMarked ρ ζ (ℓ.area L (212*u₀))) ≤
      Book.meshDense E b' (readout he) ρ T.blocks.calendar hk hL hp P ℓ i +
        surveyCost ℓ.b / z₀ := by
  refine (Book.mesh_watch E b' (readout he) garden ρ T.blocks.calendar hk hL hp P hc e hs hz
    (T.blocks.ordered he) i).trans (add_le_add le_rfl ?_)
  have hd := mul_nonneg hx.fee.le (sq_nonneg (L:ℝ))
  refine survey_cost_bound hc hx e.fine hz (P.histories_total hp) ?_ i
  intro a' k
  exact stripRare P hp hv hd T E b' (Marked.timing_size T hu) hk hL hn hm garden (sh L ℓ i a') hz hu hext
    (hs.plan.run (readout he)) (hs.plan.run ((reflectTime N M).trans (readout he))) e.start k

omit [NeZero K] [NeZero p] in
theorem dense_positive {ρ : ℝ} (T : Timing s r q V Q b d l₀ w) (E : Weeks κ l₀ m) (hL : 3 ≤ L)
    (garden : Garden H L) (hz : ℓ.zoned L)
    (hu : Outlook ℓ M R b k₀ j V θ q ε) (hext : extraTest ℓ M R b k₀ j θ q)
    (he : (M+1)*(N+1) = Q*b) (hs : Sheet ℓ N M R b k₀ j C S θ ε)
    (hc : Climb ℓ g₀ u₀ z₀ L)
    {N' : ℕ} {r' : ℝ} (hx : ClimbExtra ℓ N' M z₀ (2*Catalogue.comparison) ε r')
    (e : CircuitPlan ℓ M C S t₀ m₀ u₀ ε ζ rates loss copies)
    (hl : DenseAverage L m r w γ ζ ρ ℓ (212*u₀))
    (hγ : 0 < γ) (hfee : 2*surveyCost ℓ.b / γ ≤ z₀) :
    ∀ᶠ n : ℕ in atTop, ∀ h : ℝ,
      ∀ P : MeshLaw (L^3) ((n+1)*(m+1)) (cubicRates L r) h (w/((n+1:ℕ):ℝ)),
      P.Projected (L^3) (price L) →
      ∃ hk : 2 ≤ L^3, ∀ b' i,
        γ/2 ≤ Book.meshDense E b' (readout he) ρ T.blocks.calendar hk hL le_rfl P ℓ i := by
  filter_upwards [hl,eventually_ge_atTop 2048,eventually_ge_atTop m] with n hbox hn hm
  intro h P hv
  have ha := hbox h P hv
  have hk : 2 ≤ L^3 := by have := Nat.pow_le_pow_left hL 3; omega
  refine ⟨hk,fun b' i => ?_⟩
  have hh := ha.trans (dense_rate (D := 2*Catalogue.comparison) ρ P le_rfl hv T E hk hL
    (by omega) hm garden hz hu hext he hs hc hx e b' i)
  have ht : surveyCost ℓ.b / z₀ ≤ γ/2 := by
    rw [div_le_iff₀ hc.realpos]
    linarith only [(div_le_iff₀ hγ).mp hfee]
  linarith only [hh,ht]

end Mott.Wind

