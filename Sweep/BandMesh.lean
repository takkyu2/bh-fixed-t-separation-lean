module

public import Sweep.BandBond
public import Sweep.FoldMesh

/-! # Canonical finite-mesh estimate for the energy at long wavelengths -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott
set_option synthInstance.maxSize 512



variable {E U Ω : Type} {n m k L : ℕ}

variable {τ : Type} {p d K : ℕ} [NeZero K]

open BoxGrid Chime
variable {H N M R b a k₀ j C S : ℕ} {θ ε : ℝ}
variable [NeZero L] [NeZero (3*H)]

open Atlas
variable {r h w : ℝ} {ℓ : Layout H}
open Calendar
variable {Q V : ℕ} {s q D : ℝ}
  {T : Timing s r q V Q b d m w}


variable {u : Wind.Resolvent.Cutoffs} {l₀ l J F m₀ m₁ : ℕ} {η D₀ : ℝ}


variable {κ : ℕ}
open Cylinder
open scoped Fin.NatCast


open Wind.Resolvent Stack Short
namespace MeshLaw
open Wind.Twin Wind.Full

variable {H₁ : ℕ} {r₀ ρ : ℝ}
open Wind Wind.Recorder

open Spatial
variable {A : Bands}

def bandMesh (T : Timing s r q V Q b d l₀ w) (E : Weeks κ l₀ m)
    (hp : L^3 ≤ K) (hk : 2 ≤ K) (hL : 3 ≤ L) (n : ℕ) (hr : 0 ≤ r) (hw : 0 ≤ w)
    (hA : A.Fits L) :=
  (bondLaw L K n m hr hw).eval fun z =>
    if h0 : canonW (L^3) (cubicRates L r) 0 (w/((n+1:ℕ):ℝ)) z ≠ 0 then
      Bands.film hA (registerFilm (E.book T.blocks.calendar) hk hL hp h0)
    else 0

set_option maxHeartbeats 1600000 in
theorem mesh_bands (P : MeshLaw (L^3) ((n+1)*(m+1)) (cubicRates L r) h (w/((n+1:ℕ):ℝ)))
    (hp : L^3 ≤ K) (hv : P.Projected K D) (hd : 0 ≤ D)
    (T : Timing s r q V Q b d l₀ w) (E : Weeks κ l₀ m) (hl : 2*H ≤ l₀+1)
    (ht : κ+1 ≤ ℓ.b^ℓ.n) (hk : 2 ≤ K) (hL : 3 ≤ L)
    (hn : 2048 ≤ n+1) (hm : m ≤ n)
    (garden : Garden H L) (hz : ℓ.zoned L)
    (hu : Outlook ℓ M R b k₀ j V θ q ε)
    (hext : extraTest ℓ M R b k₀ j θ q)
    (hb : 2*(C+S) ≤ M)
    (hh : options M H ℓ.B ℓ.K * ε^(ℓ.K/2) ≤ ε^32768)
    (he : (M+1)*(N+1) = Q*b) (hs : Sheet ℓ N M R b k₀ j C S θ ε)
    (hc : Costs ℓ M C S ε)
    (hr : 0 ≤ r) (hw : 0 ≤ w)
    (hf : Stack.roomy ℓ (κ+1) M (week (κ+1) N M * F))
    (hsz : Book.GateSizes ℓ κ N M l J m₀ A.m L η)
    (hrare : Book.RareGates ℓ ε η L F) (had : Adequate u L A.Q A.m F η)
    (hA : A.Fits L) (hQ : A.Q = Book.gateCost ℓ κ N M l J) (hr₁ : η ≤ A.r)
    (ha : 1 ≤ a) (hj : Book.siteFactor m * a ≤ J)
    (H₀ : Thin L r w h) (hb₀ : boosted r ≤ strength) (hh₀ : |h| ≤ 1/8) (hd₀ : 0 ≤ D₀)
    (hq : ∀ q, sector K n m (cubicRates L r) h (w / ((n+1:ℕ):ℝ)) q ≤
      D₀ * sector K n m (cubicRates L r) h (w / ((n+1:ℕ):ℝ)) 0) :
    bandMesh T E hp hk hL n hr hw hA ≤
      A.fixedCost u L ((bondLaw L K n m hr hw).eval (Bands.bondLow hp A.R))
        ((bondLaw L K n m hr hw).eval (bondMass hp)) +
      (bondLaw L K n m hr hw).eval (fun z =>
        Bands.subtotal hA hk (E.book T.blocks.calendar) (pieces (cubicGraph L) z)) +
      48018 * projectedFourth ℓ ε L m J a D D₀ := by
  let G := hs.plan.run (readout he)
  let G' := hs.plan.run ((reflectTime N M).trans (readout he))
  let X := fun off (z : Film (Site L) K n m) => canopy ℓ.b ℓ.d ℓ.n ℓ.o (Cylinder.pad
    (ℓ.shiftOutcome garden off E T.blocks.calendar hk hL G G' θ z))
  let U := fun z => ¬∀ off, X off z
  let Y := fun z : Film (Site L) K n m => Real.exp ((peak (cubicGraph L) z:ℝ)/10)
  have hx : (P.histories K).event U ≤ (L:ℝ)^3 * upperLoss ℓ.b ℓ.d ℓ.n D (ε^3) := by
    refine ((P.histories K).event_union univ (fun off z => ¬X off z) ?_).trans ?_
    · intro z _ hn
      obtain ⟨off,hf⟩ := not_forall.mp hn
      exact ⟨off,mem_univ _,hf⟩
    simpa only [sum_const,card_univ,site_card,Nat.cast_pow,nsmul_eq_mul] using
      sum_le_sum (s := univ) fun off _ =>
        P.shift_roof hp hv hd T E hl hk hL hn hm garden off hz hu hext G G' hc
  let f := fun z => Book.fourthLoss L J a (flag (U z)) (Y z)
  have htot : (bondLaw L K n m hr hw).total = 1 := by
    rw [peak_transfer P hr hw,P.histories_total hp]
  rw [bandMesh,← Bands.fixed_eval _ htot]
  refine le_trans (b := _ + 48018 * (bondLaw L K n m hr hw).eval f) ?_
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by norm_num)))
  · rw [← Weighted.eval_mul,← Weighted.eval_add,← Weighted.eval_add]
    refine Weighted.eval_mono _ fun z hz' => ?_
    have h0 : canonW (L^3) (cubicRates L r) 0 (w/((n+1:ℕ):ℝ)) z ≠ 0 := (mem_filter.mp hz').2
    rw [dite_eq_left h0]
    exact (registerFilm (E.book T.blocks.calendar) hk hL hp h0).film_bands E
      (readout he) garden hs hA rfl (fun _ _ h => T.blocks.ordered he h) hz hc hb hh ht hf hsz
        hrare had hQ hr₁ rfl ha hj
  rw [peak_transfer P hr hw]
  have hy := peak_mean P hp H₀ hb₀ hh₀ hd₀ hq
  simp only [f,projectedFourth,Book.fourthLoss,Weighted.eval_mul,Weighted.eval_add]
  exact mul_le_mul_of_nonneg_left (add_le_add hx
    (mul_le_mul_of_nonneg_left hy (by positivity))) (by positivity)

end MeshLaw

end Mott
