module

public import Sweep.LoadExponential

/-! # Canonical occupation tails by deleting the unique incident film -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Tags
set_option synthInstance.maxSize 512

open Patch Catalogue
variable {S : Type} [Fintype S] [DecidableEq S] {p n m K k N : ℕ}
  {B : Matrix S S ℝ} {t h w β ε : ℝ}
  [NeZero K] {G : Vicinity S}


variable (H : Dilute G K n m B t) (hh : |h| ≤ 1/8)

def pop (x : S) (A : Finset (Film S K n m)) : ℝ := loads A 0 0 x

theorem pop_hit {A : Finset (Film S K n m)} {x : S} {z : Film S K n m}
    (ha : A ∈ (catalog G K n m).bags univ) (hz : z ∈ A) (hx : (0,x) ∈ support z) :
    pop x A = initial z x := by
  rw [pop,loads,prod_eq_single_of_mem z (mem_filter.mpr ⟨hz,hx⟩)]
  · rfl
  intro u hu hn
  exact (hn ((catalog G K n m).at_most_one ha (mem_filter.mp hu).1 hz
    (mem_filter.mp hu).2 hx)).elim

theorem pop_free {A : Finset (Film S K n m)} {x : S}
    (ha : A ∈ (catalog G K n m).bags (univ.erase (0,x))) : pop x A = 1 := by
  rw [Catalogue.erase_bags] at ha
  rw [pop,loads,prod_eq_one]
  · simp
  exact fun u hu => ((mem_filter.mp ha).2 u (mem_filter.mp hu).1 (mem_filter.mp hu).2).elim

def popCost (c : ℝ) := Real.exp 1 + Real.exp 1*c

include H hh
set_option maxHeartbeats 900000 in
theorem marked_exp (x : S) {c : ℝ} (hc : 0 ≤ c)
    (hr : ∀ j, (catalog G K n m).coeff (closedW B h t) excess univ j ≤
      c * (catalog G K n m).coeff (closedW B h t) excess univ 0) :
    (catalog G K n m).marked (closedW B h t) excess 0
      (fun A => Real.exp (pop x A)) ≤ popCost c := by
  let F := catalog G K n m
  let W : Film S K n m → ℝ := closedW B h t
  let Z := F.coeff W excess univ 0
  have hw := H.nonneg h
  have hz : 0 < Z := zero_lt_one.trans_le (F.coeff_zero hw _ _)
  let f := fun A : Finset (Film S K n m) => flag (charge excess A = 0) * Real.exp (pop x A)
  have h₀ : F.massOn W (univ.erase (0,x)) f ≤ Real.exp 1 * Z := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (F.coeff_mono hw excess
      (subset_univ (univ.erase (0,x))) 0) (Real.exp_pos 1).le)
    rw [Catalogue.coeff,← F.massOn_mul]
    exact (F.massOn_congr (fun A ha => by unfold f; rw [pop_free ha,mul_comm])).le
  have h₁ (z) (hu : z ∈ F.hits univ (0,x)) :
      F.massOn W (univ \ F.ban z) (fun A => f (insert z A)) ≤
        Real.exp (initial z x) * (c*Z) := by
    obtain ⟨hz',hx⟩ := F.mem_hits.mp hu
    have hb := (F.coeff_mono hw excess (subset_univ (univ \ F.ban z)) (-(excess z))).trans
      (hr _)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le)
    rw [Catalogue.coeff,← F.massOn_mul]
    refine (F.massOn_congr (fun A ha => ?_)).le
    have he : pop x (insert z A) = initial z x :=
      pop_hit (F.bags_insert hz' ha) (mem_insert_self _ _) hx
    have ht : charge excess (insert z A) = 0 ↔ charge excess A = -excess z := by
      rw [charge,sum_insert (F.fresh hz' ha),charge]; omega
    unfold f
    rw [he,ht,mul_comm]
  change F.massOn W univ f / Z ≤ popCost c
  rw [div_le_iff₀ hz,F.deletion W univ (0,x),popCost,add_mul]
  refine add_le_add h₀ ?_
  refine (sum_le_sum fun z hz => mul_le_mul_of_nonneg_left (h₁ z hz) (hw z)).trans ?_
  simp only [← mul_assoc,← sum_mul]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (exponential_hits H hh x) hc) hz.le

end Mott.Tags
