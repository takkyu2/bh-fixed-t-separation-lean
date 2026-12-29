module

public import Sweep.GeoLocal

/-! # Splitting the price of a chord between its two ends -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Sweep.Geo
set_option synthInstance.maxSize 512


def p : ℝ := 2/9
def q : ℝ := 7/9
def a : ℝ := 97531/100000
def b : ℝ := 96800/100000

def gaps : Finset ℕ := {2,4,6,8}
def mid (k : ℕ) : ℝ := if k = 2 then a else b

def discount (d : ℕ) : ℝ :=
  if d = 3 then 81766/100000 else if d = 5 then 87262/100000
  else if d = 7 then 93126/100000 else 1

def reserve (d : ℕ) := ∏ k ∈ gaps, if k < d then mid k else 1

theorem ppos : 0 < p := by norm_num [p]
theorem qpos : 0 < q := by norm_num [q]
theorem pq : p + q = 1 := by norm_num [p,q]
theorem mid_pos (k : ℕ) : 0 < mid k := by unfold mid; split <;> norm_num [a,b]
theorem mid_le (k : ℕ) : mid k ≤ 1 := by unfold mid; split <;> norm_num [a,b]
theorem disc_pos (d : ℕ) : 0 < discount d := by unfold discount; split_ifs <;> norm_num

theorem gap_pos {k : ℕ} (h : k ∈ gaps) : 0 < k := by
  simp [gaps] at h; omega

theorem res_pos (d : ℕ) : 0 < reserve d :=
  prod_pos fun k _ => by split <;> first | exact mid_pos k | exact one_pos

theorem res_small {d : ℕ} (hd : d ≤ 2) : reserve d = 1 := by
  unfold reserve
  refine prod_eq_one fun k hk => ite_eq_right ?_
  simp [gaps] at hk; omega

theorem reserve_bound (d : ℕ) : q ≤ discount d * (reserve d)^2 := by
  by_cases h : d ≤ 8
  · interval_cases d <;> norm_num [q,discount,reserve,gaps,mid,a,b]
  have h' : ∀ k ∈ gaps, k < d := by
    intro k hk
    simp [gaps] at hk; omega
  rw [reserve,prod_congr rfl (g := mid) (fun k hk => ite_eq_left (h' k hk))]
  have he : discount d = 1 := by unfold discount; split_ifs <;> first | rfl | omega
  rw [he]
  norm_num [q,gaps,mid,a,b]

variable {S : Type} {f : ℕ → S} {u : S} {T : Finset ℕ}

/-- No intervening point on this part of the path is the proposed midpoint. -/
def clear (f : ℕ → S) (u : S) (i k : ℕ) := ∀ j, i ≤ j → j ≤ i+k → f j ≠ u

def links (f : ℕ → S) (u : S) (T : Finset ℕ) (k : ℕ) :=
  T.filter (fun i => i+k ∈ T ∧ clear f u i k)

def bill (f : ℕ → S) (u : S) (T : Finset ℕ) :=
  ∏ k ∈ gaps, mid k ^ (links f u T k).card

theorem bill_pos (f : ℕ → S) (u : S) (T : Finset ℕ) : 0 < bill f u T :=
  prod_pos fun k _ => pow_pos (mid_pos k) _

theorem link_bound {r : ℕ} (he : f r = u) (T : Finset ℕ) (k : ℕ) :
    (links f u T k).card ≤ (T.filter fun i => k < Nat.dist i r).card := by
  refine card_le_card_of_injOn (fun i => if i < r then i else i+k) ?_ ?_
  · intro i hi
    obtain ⟨hi,hi',hc⟩ := mem_filter.mp hi
    have ho : r < i ∨ i+k < r := by
      by_contra! h
      exact hc r h.1 h.2 he
    rw [mem_coe,mem_filter]
    unfold Nat.dist
    dsimp only
    split <;> exact ⟨by assumption, by omega⟩
  intro i hi j hj hij
  dsimp at hij
  split_ifs at hij <;> omega

theorem inside {r : ℕ} (he : f r = u) (T : Finset ℕ) :
    ∏ i ∈ T, reserve (Nat.dist i r) ≤ bill f u T := by
  unfold reserve bill
  rw [Finset.prod_comm]
  refine prod_le_prod₀ (fun k _ => prod_nonneg (fun i _ =>
    ite_nonneg (mid_pos k).le zero_le_one)) fun k _ => ?_
  rw [← prod_filter,prod_const]
  exact pow_le_pow_of_le_one (mid_pos k).le (mid_le k) (link_bound he T k)

end Sweep.Geo
