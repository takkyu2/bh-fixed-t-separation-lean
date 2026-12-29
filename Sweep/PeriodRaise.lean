module

public import Sweep.PeriodSlot

/-! # Using the same density with any larger auxiliary scale allowed by the marking count -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Scene.Trial
set_option synthInstance.maxSize 512


open Wind Wind.Resolvent Wind.Full Spatial Sweep.Chain Sweep.FilmEnergy
variable {τ : Type} {L M K n m d a : ℕ} [NeZero K] [NeZero L] [NeZero M]
  [Fintype τ] [DecidableEq τ] {s r w : ℝ} {cal : Calendar τ m d}

variable (P : Trial cal s r w a L K)

set_option exponentiation.threshold 2500000
variable {B : Book τ L K n m (L^3) d} {π : Reel (L^3) n m}
open Spray Wind.Scale


variable {j k : ℕ} {u : Site L}


def resized (j : ℕ) : Bands := {P.A with H := j^1000, t := j, R := L}

omit [DecidableEq τ] [Fintype τ] [NeZero L] [NeZero K] in
theorem resize (hj : P.A.t ≤ j) (hu : j^1000 ≤ marks L) :
    (P.resized j).Input L (marks L) := by
  refine ⟨P.hi.large.trans hj,P.hi.boxes.trans hj,P.hi.length.trans hj,P.hi.depth.trans hj,
    rfl,hu,P.hi.density,P.hi.mass,P.hi.steps,?_,le_rfl⟩
  have ht := (Nat.pow_le_pow_left hu 2400).trans (marks_side L)
  rw [← pow_mul] at ht
  have hp := P.hi.pos.trans_le hj
  change (j:ℝ)^100000 ≤ L
  exact_mod_cast (Nat.pow_le_pow_right hp (by decide : 100000 ≤ 1000*2400)).trans ht

def wrong (j : ℕ) (u : Site L) : Test τ L K n m d := fun B π y =>
  flag (∃ z, B.floorSite z = u ∧ ¬ (z ∈ kept (smallCircuit B π) y ↔
    z ∈ lasting ((smallCircuit B π).run y.1) (j^8000)))

theorem wrong_le (hπ : B.Aligned π) (h : B.preparedFor P.A.Q P.A.m P.A.r)
    (hj : P.A.t ≤ j) (hu : j^1000 ≤ marks L) (u : Site L) :
    (P.draw B).eval (wrong j u B π) ≤ 1/(j:ℝ)^979 := by
  obtain ⟨hq,η,F,_,hd,ho⟩ := h
  have hh := P.resize hj hu
  let E := smallCircuit B π
  let T := univ.filter fun x => B.floorSite x = u
  let f := fun x (y : Toss B.Mark × Toss (activeFilm B)) =>
    ¬(x ∈ kept E y ↔ x ∈ lasting (E.run y.1) (j^8000))
  refine ((P.draw B).event_union T f ?_ (g := fun y => ∃ x, B.floorSite x = u ∧ f x y)).trans ?_
  · rintro y _ ⟨z,hz,he⟩
    exact ⟨z,mem_filter.mpr ⟨mem_univ _,hz⟩,he⟩
  refine (sum_le_sum (s := T) fun z _ => hh.slot_fee (B.floor_built π)
    (B.floor_embedded hπ.follows) hq hd (ho π hπ) z).trans ?_
  rw [sum_const,nsmul_eq_mul]
  have hc : #T ≤ j := (count_site _ _).symm.trans_le ((hq u).trans (P.hi.boxes.trans hj))
  have hp := P.hi.pos.trans_le hj
  change (#T:ℝ)*(1/(j:ℝ)^980) ≤ _
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (by positivity)).trans_eq ?_
  rw [pow_succ (j:ℝ) 979,← div_div, mul_div_cancel₀ _ (by positivity : (j:ℝ) ≠ 0)]

end Mott.Scene.Trial
