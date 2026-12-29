module

public import Sweep.CoverCost
public import Sweep.SlotBelow

/-! # A populated clock gives bounded bands for every alignment -/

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


omit [NeZero (3*H)] [NeZero L] in
theorem RareGates.roof_lt (hg : RareGates ℓ ε η L F) (hL : 2 ≤ (L:ℝ)^12) :
    roofLoss ℓ ε < 1 := by
  let V := (L:ℝ)^12
  have hp : 1 < V := lt_of_lt_of_le one_lt_two hL
  have h₁ := Bound.zero zero_le_one le_rfl V
  have hh := hg.tiles.mul (hg.tiles.mul (h₁.mul hg.roof))
  apply lt_of_mul_lt_mul_left _ (pow_nonneg (zero_le_one.trans hp.le) 24)
  rw [mul_one]
  refine lt_of_le_of_lt ?_ (pow_lt_pow_right₀ hp (by decide : 2 < 24))
  refine le_trans (le_of_eq ?_) hh.2
  unfold V roofLoss upperLoss tileCount
  ring

include ha in
theorem lit_bands (hcal :  B.cal = h.book D)
    (ho : StrictMono (fun i => D.layer (α (finProdFinEquiv.symm i))))
    (hz : ℓ.zoned L) (hc : Costs ℓ M C S ε)
    (hb : 2*(C+S) ≤ M) (hh : options M H ℓ.B ℓ.K * ε^(ℓ.K/2) ≤ ε^32768)
    (ht : k+1 ≤ ℓ.b^ℓ.n) (hd : Stack.roomy ℓ (k+1) M (week (k+1) N M * F))
    (hs : GateSizes ℓ k N M l J m₀ m₁ L η)
    (hy : B.lit h α g hu)
    (hg : RareGates ℓ ε η L F) (ht' : Adequate u L (gateCost ℓ k N M l J) m₁ F η) :
    B.boundedBands h (inRadius ℓ) := by
  have he (off : Site L) : ∃ c, B.established h α ha g off ℓ (week (k+1) N M * F) c := by
    by_contra! hn
    have ht' := (B.establish h α ha g off hcal ho hu hz hc hb hh ht hd (hy off)).trans_lt
      (hg.roof_lt (by linarith only [ht'.large]))
    rw [Weighted.event_flag] at ht'
    simp only [flag,hn,not_false_eq_true,ite_true,Weighted.eval_const,Coins.total,
      one_mul,lt_self_iff_false] at ht'
  let i : ℓ.Index l := 0
  let ℓ' := ℓ.crop hs.below i
  have hr : margins ℓ' (scope m₀ (rangeIn ℓ' k N M)) := hs.room
  have hz' := hz.crop hs.above hs.below i
  refine ⟨inRadius_pos ℓ,fun b x => ?_⟩
  let off := placeCenter ℓ' (scope m₀ (rangeIn ℓ' k N M)) x
  obtain ⟨c,he'⟩ := he off
  exact B.established_vigil h α ha g off hz' ((hr.surround hz' x).center x (by simp))
    (B.established_crop h α ha g off he' hs.above hs.below i) b

end Book
end Mott
