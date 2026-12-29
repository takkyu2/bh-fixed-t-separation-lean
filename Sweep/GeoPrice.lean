module

public import Sweep.GeoPairs
public import Sweep.GeoExterior

/-! # A shortest path event with split predecessor mass fits the local price -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Sweep.Geo
set_option synthInstance.maxSize 512

variable {S : Type} {A : S → Finset S} {f : ℕ → S} {u : S} {i j k n : ℕ}

theorem both_ends (hA : Network A) (f : ℕ → S) (i j : ℕ) :
    wedge A f reserve i j * wedge A f reserve j i =
      if f i ∈ A (f j) then reserve (Nat.dist i j) else 1 := by
  have he : f j ∈ A (f i) ↔ f i ∈ A (f j) := ⟨hA.symm,hA.symm⟩
  simp only [wedge,he,Nat.dist]
  rcases lt_trichotomy i j with h|h|h
  · simp [h,not_lt.mpr h.le,Nat.sub_eq_zero_of_le h.le]
  · simp [h,hA.simple]
  simp [h,not_lt.mpr h.le,Nat.sub_eq_zero_of_le h.le]

theorem endpoint_product (hA : Network A) (f : ℕ → S) (n : ℕ) :
    pairProduct A f n reserve * pairProduct A f n reserve =
      ∏ j ∈ range (n+1), ∏ i ∈ contacts A f n (f j), reserve (Nat.dist i j) := by
  unfold pairProduct
  conv_lhs => rhs; rw [Finset.prod_comm]
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun j _ => ?_
  rw [← prod_mul_distrib,contacts,prod_filter]
  exact prod_congr rfl fun i _ => both_ends hA f i j

theorem actual_pos (d : ℕ) : 0 < actual d := by
  unfold actual; split <;> first | exact ppos | exact qpos

theorem required_pos (d : ℕ) : 0 < required d := by
  unfold required; split <;> first | exact ppos | exact one_pos

theorem pairs_pos (A : S → Finset S) (f : ℕ → S) (n : ℕ)
    {r : ℕ → ℝ} (hr : ∀ d, 0 < r d) : 0 < pairProduct A f n r := by
  exact prod_pos fun _ _ => prod_pos fun _ _ => by
    unfold wedge; split <;> first | exact hr _ | exact one_pos

theorem paid (d : ℕ) :
    actual d ≤ (required d * discount d) * (reserve d * reserve d) := by
  by_cases hd : d = 1
  · subst d
    rw [res_small (by decide : 1 ≤ 2)]
    simp [actual,required,discount]
  simpa [actual,required,hd,sq] using reserve_bound d

theorem actual_le (hA : Network A) (f : ℕ → S) (n : ℕ) :
    pairProduct A f n actual ≤ pairProduct A f n required * pairProduct A f n discount *
      ∏ j ∈ range (n+1), ∏ i ∈ contacts A f n (f j), reserve (Nat.dist i j) := by
  rw [← endpoint_product hA,← pairs_mul,← pairs_mul,← pairs_mul]
  have h (i j : ℕ) : 0 ≤ wedge A f actual i j := by
    unfold wedge; split <;> first | exact (actual_pos _).le | exact zero_le_one
  refine prod_le_prod₀ (fun _ _ => prod_nonneg fun _ _ => h _ _)
    fun j _ => prod_le_prod₀ (fun _ _ => h _ _) fun i _ => ?_
  unfold wedge
  split <;> first | exact paid _ | exact le_rfl

variable [DecidableEq S]

theorem internal_le (hA : Network A) (h : Route A f n) :
    pairProduct A f n actual ≤ pairProduct A f n required * pairProduct A f n discount *
      ∏ u ∈ track f n, bill f u (contacts A f n u) := by
  have hi : Set.InjOn f (range (n+1)) :=
    fun i hi j hj => h.inj _ (Nat.le_of_lt_succ (mem_range.mp hi)) _
      (Nat.le_of_lt_succ (mem_range.mp hj))
  refine (actual_le hA f n).trans ?_
  rw [track,prod_image hi]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (pairs_pos A f n required_pos).le
    (pairs_pos A f n disc_pos).le)
  exact prod_le_prod₀ (fun _ _ => prod_nonneg fun _ _ => (res_pos _).le)
    fun j _ => inside (rfl : f j = f j) _

variable [Fintype S]

def externalCost (A : S → Finset S) (f : ℕ → S) (n : ℕ) (u : S) :=
  chance (contacts A f n u).card (starts (contacts A f n u) 2).card

omit [DecidableEq S] [Fintype S] in
theorem external_pos (A : S → Finset S) (f : ℕ → S) (n : ℕ) (u : S) :
    0 ≤ externalCost A f n u := by
  have := ppos
  have := qpos
  unfold externalCost chance
  positivity

theorem priced (hA : Network A) (h : Route A f n) :
    pairProduct A f n actual * ∏ u ∈ (track f n)ᶜ, externalCost A f n u ≤ tariff A f n := by
  rw [tariff_factor hA h,← prod_mul_prod_compl (track f n),← mul_assoc]
  exact mul_le_mul (internal_le hA h)
    (prod_le_prod₀ (fun _ _ => external_pos _ _ _ _) fun u hu =>
      outside (contacts_bound hA h u) fun k _ => external_links (mem_compl.mp hu) _ k)
    (prod_nonneg fun _ _ => external_pos _ _ _ _)
    ((pairs_pos _ _ _ actual_pos).le.trans (internal_le hA h))

end Sweep.Geo
