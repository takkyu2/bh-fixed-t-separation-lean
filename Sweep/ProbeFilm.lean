module

public import Sweep.ProbeCost

/-! # Joint cost on one film, including arbitrarily crowded films -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott
set_option synthInstance.maxSize 512



variable {τ : Type} {L K p n m k l₀ d N M : ℕ}


open Chime BoxGrid Atlas
variable [NeZero K] [NeZero L] {T H R b₀ k₀ j a C S J : ℕ} {θ ε : ℝ}

namespace Book
variable (B : Book (Fin (k+1) × τ) L K n m p d)
  (h : Weeks k l₀ m) {b f : Fin (k+1)} {i : B.Mark} {π : Reel p n m}
  (α : Stamp N M ≃ τ)

variable [NeZero (3*H)] [NeZero p] [DecidableEq τ]
  (ha : B.Aligned π) (g : Garden H L) (off : Site L) (w : Fin (k+1) → Point → τ → Chime (3*H))
  (ξ : Wiring ((k+1)*p)) {ℓ : Layout H} {A₀ : Fin (k+1) → Point → Prop}


open Stack Wind.Resolvent Sweep.Chain
variable {D : Calendar τ l₀ d} {c : Toss B.Mark} {l F m₀ : ℕ}


open Cylinder
variable [Fintype τ] {η : ℝ}
variable (hu : Sheet ℓ N M R b₀ k₀ j C S θ ε)

open Short

def wiringTail (ℓ : Layout H) (ε η : ℝ) (L J F : ℕ) :=
  (L:ℝ)^3 * roofLoss ℓ ε + (↑(J*L^3:ℕ):ℝ) * Real.exp (-η*F)

def probeFee (ℓ : Layout H) (ε η : ℝ) (L J F a : ℕ) (X Y : ℝ) :=
  errorCost η (J*L^3) * (wiringTail ℓ ε η L J F + X + densityTail a * Y)

theorem film_error (hcal : B.cal = h.book D)
    (ho : StrictMono (fun i => D.layer (α (finProdFinEquiv.symm i))))
    (hz : ℓ.zoned L) (hc : Costs ℓ M C S ε)
    (hb : 2*(C+S) ≤ M) (hh : options M H ℓ.B ℓ.K * ε^(ℓ.K/2) ≤ ε^32768)
    (ht₀ : k+1 ≤ ℓ.b^ℓ.n) (hd : Stack.roomy ℓ (k+1) M (week (k+1) N M * F))
    (hs : RouteSizes ℓ k N M l J m₀ L η) (he : 0 < η) (hv : η ≤ 1/2)
    (ha₀ : 1 ≤ a) (hj : siteFactor m * a ≤ J) :
    filmLoss B he hv (comparisonCost ℓ k N M l J) m₀ ≤
      probeFee ℓ ε η L J F a (flag (¬B.lit h α g hu))
        (Real.exp ((peak (cubicGraph L) B.z:ℝ)/10)) := by
  rw [filmLoss,← Weighted.positive_eval]
  refine Weighted.eval_upper _ (by rw [Weighted.positive_total,spool_total]) ?_
  intro π hπ
  let z := peak (cubicGraph L) B.z
  have h₁ := hc.positive
  have hw : 0 ≤ wiringTail ℓ ε η L J F := by
    unfold wiringTail roofLoss upperLoss
    positivity
  have hp := error_nonneg he (J*L^3)
  have ht : 0 ≤ densityTail a * Real.exp ((z:ℝ)/10) :=
    mul_nonneg (densityTail_pos _).le (Real.exp_pos _).le
  have hy := flag_nonneg (¬B.lit h α g hu)
  have hx : boardLoss B he hv (comparisonCost ℓ k N M l J) m₀ (B.straight π) ≤
      errorCost η #(activeFilm B) := by
    unfold boardLoss
    simpa only [Fintype.card_coe] using loss_cap (smallCircuit B (B.straight π)) he hv
      (Wind.Resolvent.place B.chart.site _) (comparisonCost ℓ k N M l J) m₀
  unfold probeFee
  by_cases hz' : z ≤ a
  · have hj' : siteFactor m * z ≤ J := (Nat.mul_le_mul_left _ hz').trans hj
    have hsize := B.active_size.trans (Nat.mul_le_mul_right _ hj')
    have hcost := error_mono hsize he
    by_cases hlit : B.lit h α g hu
    · have hc' : B.crowdedFilm J := fun x => (B.active_density x).trans hj'
      have ha' := B.aligned (B.chart.follows_of_ne (mem_filter.mp hπ).2)
      refine (B.board_error h α ha' g hu hcal ho hz hc hb hh ht₀ hd hs he hv hlit hc').trans ?_
      have hr : 0 ≤ roofLoss ℓ ε := by unfold roofLoss upperLoss; positivity
      refine mul_le_mul hcost (le_trans ?_ ((le_add_of_nonneg_right hy).trans
        (le_add_of_nonneg_right ht))) (by positivity) hp
      unfold wiringTail
      gcongr
    refine (hx.trans hcost).trans (le_mul_of_one_le_right hp ?_)
    rw [flag_one hlit]
    exact le_trans (le_add_of_nonneg_left hw) (le_add_of_nonneg_right ht)
  have hj' := (Nat.le_mul_of_pos_right (siteFactor m) ha₀).trans hj
  have hsize : #(activeFilm B) ≤ J*L^3*z :=
    B.active_size.trans (by rw [mul_right_comm J]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right z hj'))
  refine (hx.trans ((error_mono hsize he).trans (error_cube he _ (by omega : 1 ≤ z)))).trans ?_
  exact mul_le_mul_of_nonneg_left ((cube_le_exp (by omega : a ≤ z)).trans
    (le_add_of_nonneg_left (add_nonneg hw hy))) hp

end Book
end Mott
