module

public import Sweep.GeoMids

/-! # Factoring the full product over ordered pairs of sites on the path -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Sweep.Geo
set_option synthInstance.maxSize 512

variable {S : Type} {A : S → Finset S} {f : ℕ → S} {u : S} {i j k n : ℕ}

def wedge (A : S → Finset S) (f : ℕ → S) (r : ℕ → ℝ) (i j : ℕ) : ℝ :=
  if i < j ∧ f i ∈ A (f j) then r (j-i) else 1

def pairProduct (A : S → Finset S) (f : ℕ → S) (n : ℕ) (r : ℕ → ℝ) : ℝ :=
  ∏ j ∈ range (n+1), ∏ i ∈ range (n+1), wedge A f r i j

def required (d : ℕ) : ℝ := if d = 1 then p else 1
def actual (d : ℕ) : ℝ := if d = 1 then p else q

theorem wedge_mul (A : S → Finset S) (f : ℕ → S) (r t : ℕ → ℝ) (i j : ℕ) :
    wedge A f (fun d => r d * t d) i j = wedge A f r i j * wedge A f t i j := by
  unfold wedge; split <;> simp

theorem pairs_mul (A : S → Finset S) (f : ℕ → S) (n : ℕ) (r t : ℕ → ℝ) :
    pairProduct A f n (fun d => r d * t d) = pairProduct A f n r * pairProduct A f n t := by
  simp only [pairProduct,wedge_mul,prod_mul_distrib]

theorem at_zero (A : S → Finset S) (f : ℕ → S) (r : ℕ → ℝ) (n : ℕ) :
    ∏ i ∈ range (n+1), wedge A f r i 0 = 1 := by simp [wedge]

def atGap (k : ℕ) (c : ℝ) (d : ℕ) : ℝ := if k = d then c else 1

theorem leg (A : S → Finset S) (f : ℕ → S) (hj : j ≤ n) (hk : 0 < k) (c : ℝ) :
    ∏ i ∈ range (n+1), wedge A f (atGap k c) i j =
      if sees A (f j) (past f j) k then c else 1 := by
  rw [prod_eq_single_of_mem (j-k) (mem_range.mpr (by omega))]
  · simp only [past_sees hk,wedge,atGap]
    by_cases h : k ≤ j
    · simp [h,show j-k < j by omega,show j-(j-k) = k by omega]
    simp [h,show k ≠ j-(j-k) by omega]
  intro i _ hi
  unfold wedge atGap
  split_ifs <;> first | rfl | omega

theorem disc_split (d : ℕ) : discount d =
    atGap 3 (81766/100000) d * atGap 5 (87262/100000) d * atGap 7 (93126/100000) d := by
  unfold atGap discount
  split_ifs <;> first | omega | norm_num

theorem required_leg (hA : Network A) (h : Route A f n) (hj : j < n) :
    ∏ i ∈ range (n+1), wedge A f required i (j+1) = p := by
  have he : required = atGap 1 p := by ext d; simp [required,atGap,eq_comm]
  rw [he,leg A f hj (by decide)]
  exact ite_eq_left ((past_sees (by decide : 0 < 1)).mpr
    ⟨by omega,by simpa using hA.symm (h.moves _ hj)⟩)

theorem discount_leg (A : S → Finset S) (f : ℕ → S) (hj : j ≤ n) :
    ∏ i ∈ range (n+1), wedge A f discount i j =
      gate A (f j) (past f j) 3 81766 * gate A (f j) (past f j) 5 87262 *
      gate A (f j) (past f j) 7 93126 := by
  rw [funext disc_split]
  simp only [wedge_mul,prod_mul_distrib,leg A f hj (by decide : 0 < 3),
    leg A f hj (by decide : 0 < 5),leg A f hj (by decide : 0 < 7)]
  norm_num [gate,unit]

variable [DecidableEq S]

def tariff (A : S → Finset S) (f : ℕ → S) (n : ℕ) :=
  ∏ j ∈ range n, pay A (f (j+1)) (past f (j+1))

theorem pay_factor (hA : Network A) (h : Route A f n) (hj : j < n) :
    pay A (f (j+1)) (past f (j+1)) =
      ((∏ i ∈ range (n+1), wedge A f required i (j+1)) *
       (∏ i ∈ range (n+1), wedge A f discount i (j+1))) * part A f (j+1) := by
  rw [required_leg hA h hj,discount_leg A f hj]
  norm_num [pay,part,p,gaps,mid,a,b,unit]
  ring

theorem tariff_factor [Fintype S] (hA : Network A) (h : Route A f n) :
    tariff A f n = pairProduct A f n required * pairProduct A f n discount *
      ∏ u, bill f u (contacts A f n u) := by
  rw [tariff,prod_congr rfl (fun j hj => pay_factor hA h (mem_range.mp hj)),
    prod_mul_distrib,prod_mul_distrib,all_mid hA f n]
  unfold pairProduct
  rw [prod_range_succ',at_zero,mul_one,prod_range_succ' (f := fun j =>
    ∏ i ∈ range (n+1), wedge A f discount i j),at_zero,mul_one]

end Sweep.Geo
