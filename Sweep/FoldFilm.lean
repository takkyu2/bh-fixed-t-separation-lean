module

public import Sweep.FoldBoard

/-! # The factor of two averaged over the physical films -/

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


variable {a₁ a₂ : Fin p}
  {V : Toss B.Mark → Port ((k+1)*p) N M → Fin p}

variable [Fintype τ] {P : Finset (activeFilm B)} {x : activeFilm B} {o : Site L}

open Cylinder Wind.Scale Short
variable {η : ℝ} {m₁ : ℕ} {u : Cutoffs}
variable (hu : Sheet ℓ N M R b₀ k₀ j C S θ ε)


open Wind Wind.Recorder
variable {ρ r₀ : ℝ} {H₀ : ℕ}

def markedFilm (hr : 0 < r₀) (hs : r₀ ≤ 1/2) (i : Axis) (b : Option Bool) :=
  (spool B.slots B.z).eval fun π => B.markedBoard hr hs (B.straight π) i b

set_option maxHeartbeats 900000 in
theorem film_factor (hcal : B.cal = h.book D)
    (ho : StrictMono (fun i => D.layer (α (finProdFinEquiv.symm i))))
    (hz : ℓ.zoned L) (hc : Costs ℓ M C S ε)
    (hb : 2*(C+S) ≤ M) (hh : options M H ℓ.B ℓ.K * ε^(ℓ.K/2) ≤ ε^32768)
    (ht : k+1 ≤ ℓ.b^ℓ.n) (hd : Stack.roomy ℓ (k+1) M (week (k+1) N M * F))
    (hs : GateSizes ℓ k N M l J m₀ m₁ L η)
    (hg : RareGates ℓ ε η L F) (ht' : Adequate u L (gateCost ℓ k N M l J) m₁ F η)
    (hwin : Window.Range L H₀ (gateCost ℓ k N M l J) m₁)
    (htime : u.N ≤ u.n) (hF : F ≤ L^3) (hr : η ≤ Window.coarse L H₀)
    (hp : p = L^3) (ha₀ : 1 ≤ a) (hj : siteFactor m * a ≤ J) (i : Axis) (b : Option Bool) :
    |Window.multiplier b*((L:ℝ)^2 * (spool B.slots B.z).eval (fun π =>
      self (filmD B.slots (seam i) B.z) (dial π))) - B.markedFilm hwin.pins_pos hwin.pins_small i b| ≤
      Window.remainder L (gateCost ℓ k N M l J) m₁ H₀ u (bondSum B.slots B.z i (fun _ => 1)^2)
        ((bondSum B.slots B.z i (fun _ => 1)^2)^2) (bondMass B.slots B.z)
        (bondMass B.slots B.z ^ 2) +
      3 * fourthLoss L J a (flag (¬B.lit h α g hu)) (Real.exp ((peak (cubicGraph L) B.z:ℝ)/10)) := by
  rw [← B.align_law,markedFilm,← Weighted.eval_mul,← Weighted.eval_mul,← Weighted.eval_sub,
    ← Weighted.positive_eval]
  refine (Weighted.abs_eval _ _).trans ?_
  refine Weighted.eval_upper _ (by rw [Weighted.positive_total,spool_total]) ?_
  intro π hπ
  let z := peak (cubicGraph L) B.z
  have hy := flag_nonneg (¬B.lit h α g hu)
  have ha' := B.aligned (B.chart.follows_of_ne (mem_filter.mp hπ).2)
  have hm : 0 ≤ bondMass B.slots B.z := by
    rw [← bond_mass B ha'.follows (fun _ => false)]
    exact base_pos _ _ _
  have h₁ := Window.remainder_pos L (gateCost ℓ k N M l J) m₁ H₀ u
    (sq_nonneg (bondSum B.slots B.z i (fun _ => 1)))
    (sq_nonneg (bondSum B.slots B.z i (fun _ => 1)^2)) hm (sq_nonneg (bondMass B.slots B.z))
  have h₂ := onBoard_loss B ha'.follows hwin.pins_pos hwin.pins_small i b
  unfold onBoard at h₂
  simp only [Contacts.circuit_run] at h₂
  by_cases hz' : z ≤ a
  · have hj' : siteFactor m * z ≤ J := (Nat.mul_le_mul_left _ hz').trans hj
    have hsize := B.active_size.trans (Nat.mul_le_mul_right _ hj')
    by_cases hlit : B.lit h α g hu
    · have hc' : B.crowdedFilm J := fun x => (B.active_density x).trans hj'
      have hb' := B.gate_factor h α ha' g hu hcal ho hz hc hb hh ht hd hs hlit hc' hg ht' hp hwin htime hF hr i b
      simp only [onBoard,Contacts.circuit_run] at hb'
      refine hb'.trans (le_add_of_nonneg_right ?_)
      unfold fourthLoss
      positivity
    refine h₂.trans (le_trans ?_ (le_add_of_nonneg_left h₁))
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    unfold fourthLoss
    rw [flag_one hlit]
    exact (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hsize) 4).trans
      (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity)))
  have hj' := (Nat.le_mul_of_pos_right (siteFactor m) ha₀).trans hj
  have hsize : #(activeFilm B) ≤ J*L^3*z :=
    B.active_size.trans (by rw [mul_right_comm J]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right z hj'))
  refine h₂.trans (le_trans ?_ (le_add_of_nonneg_left h₁))
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  refine (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hsize) 4).trans ?_
  rw [Nat.cast_mul,mul_pow,fourthLoss]
  exact mul_le_mul_of_nonneg_left ((quartic_tail (by omega : a ≤ z)).trans
    (le_add_of_nonneg_left hy)) (by positivity)

end Book
end Mott
