module

public import Sweep.ProbeFilm

/-! # Uniform comparison cost of the canonical mesh after averaging over all the translated tests -/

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


variable {l₀ l J F m₀ : ℕ} {η D₀ : ℝ}


variable {κ : ℕ}
open Cylinder
open scoped Fin.NatCast


open Wind.Resolvent Stack Short
namespace MeshLaw

def projectedFee (ℓ : Layout H) (ε η : ℝ) (L m J F a : ℕ) (D D₀ : ℝ) :=
  Book.probeFee ℓ ε η L J F a ((L:ℝ)^3 * upperLoss ℓ.b ℓ.d ℓ.n D (ε^3)) (peakCap L m D₀)

set_option maxHeartbeats 650000 in
theorem mesh_loss (P : MeshLaw (L^3) ((n+1)*(m+1)) (cubicRates L r) h (w/((n+1:ℕ):ℝ)))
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
    (hsz : Book.RouteSizes ℓ κ N M l J m₀ L η) (he₀ : 0 < η) (hu₀ : η ≤ 1/2)
    (ha : 1 ≤ a) (hj : Book.siteFactor m * a ≤ J)
    (H₀ : Thin L r w h) (hb₀ : boosted r ≤ strength) (hh₀ : |h| ≤ 1/8) (hd₀ : 0 ≤ D₀)
    (hq : ∀ q, sector K n m (cubicRates L r) h (w / ((n+1:ℕ):ℝ)) q ≤
      D₀ * sector K n m (cubicRates L r) h (w / ((n+1:ℕ):ℝ)) 0) :
    meshLoss (E.book T.blocks.calendar) hL hk hp n hr hw he₀ hu₀
      (Book.comparisonCost ℓ κ N M l J) m₀ ≤
        projectedFee ℓ ε η L m J F a D D₀ := by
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
  let f := fun z => Book.probeFee ℓ ε η L J F a (flag (U z)) (Y z)
  refine le_trans (b := (Wind.Full.bondLaw L K n m hr hw).eval f) ?_ ?_
  · unfold meshLoss
    refine Weighted.eval_mono _ fun z hz' => ?_
    have h0 : canonW (L^3) (cubicRates L r) 0 (w/((n+1:ℕ):ℝ)) z ≠ 0 := (mem_filter.mp hz').2
    rw [dite_eq_left h0]
    exact (registerFilm (E.book T.blocks.calendar) hk hL hp h0).film_error E
      (readout he) garden hs rfl (fun _ _ h => T.blocks.ordered he h) hz hc hb hh ht hf hsz he₀ hu₀ ha hj
  rw [peak_transfer P hr hw]
  have hy := peak_mean P hp H₀ hb₀ hh₀ hd₀ hq
  simp only [f,projectedFee,Book.probeFee,Weighted.eval_mul,Weighted.eval_add,
    Weighted.const_eval _ (P.histories_total hp)]
  exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl hx)
    (mul_le_mul_of_nonneg_left hy (densityTail_pos _).le)) (error_nonneg he₀ _)

end MeshLaw
end Mott
