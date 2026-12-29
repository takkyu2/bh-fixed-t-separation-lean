module

public import Sweep.GeoRoute

/-! # Exchanging the order of midpoint and arrival products -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Sweep.Geo
set_option synthInstance.maxSize 512

variable {S : Type} {A : S → Finset S} {f : ℕ → S} {u : S} {i j k n : ℕ}

variable [DecidableEq S]

def part (A : S → Finset S) (f : ℕ → S) (j : ℕ) :=
  ∏ k ∈ gaps, mid k ^ (mids A (f j) (past f j) k).card

theorem mem_mid (hA : Network A) (hk : 0 < k) (hj : j ≤ n) :
    u ∈ mids A (f j) (past f j) k ↔
      k ≤ j ∧ j-k ∈ links f u (contacts A f n u) k := by
  rw [mids,mem_filter,past_sees hk]
  constructor
  · rintro ⟨hu,⟨h,h'⟩,hc⟩
    exact ⟨h,mem_filter.mpr ⟨in_contacts.mpr ⟨by omega,h'⟩,
      by rw [Nat.sub_add_cancel h]; exact in_contacts.mpr ⟨hj,hA.symm hu⟩,
      (past_clear h (fun he => hA.simple _ (he ▸ hu))).mp hc⟩⟩
  rintro ⟨h,h'⟩
  obtain ⟨h₁,h₂,h₃⟩ := mem_filter.mp h'
  rw [Nat.sub_add_cancel h] at h₂
  have hi := (in_contacts.mp h₂).2
  exact ⟨hA.symm hi,⟨h,(in_contacts.mp h₁).2⟩,
    (past_clear h (fun he => hA.simple _ (he ▸ hi))).mpr h₃⟩

theorem card_mid (hA : Network A) (f : ℕ → S) (n : ℕ) (u : S) (hk : 0 < k) :
    ((range n).filter fun i => u ∈ mids A (f (i+1)) (past f (i+1)) k).card =
      (links f u (contacts A f n u) k).card := by
  apply card_bij' (fun i _ => i+1-k) (fun i _ => i+k-1)
  · intro i hi
    obtain ⟨hi,hu⟩ := mem_filter.mp hi
    exact ((mem_mid hA hk (mem_range.mp hi)).mp hu).2
  · intro i hi
    have hj := (in_contacts.mp (mem_filter.mp hi).2.1).1
    refine mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩
    rw [show i+k-1+1 = i+k by omega,mem_mid hA hk hj,Nat.add_sub_cancel]
    exact ⟨by omega,hi⟩
  · intro i hi
    obtain ⟨hi,hu⟩ := mem_filter.mp hi
    have hh := ((mem_mid hA hk (mem_range.mp hi)).mp hu).1
    omega
  · intro i _
    omega

variable [Fintype S]

theorem total_mid (hA : Network A) (f : ℕ → S) (n : ℕ) (hk : 0 < k) :
    ∏ i ∈ range n, mid k ^ (mids A (f (i+1)) (past f (i+1)) k).card =
      ∏ u, mid k ^ (links f u (contacts A f n u) k).card := by
  let B i := mids A (f (i+1)) (past f (i+1)) k
  have h (i : ℕ) : mid k ^ (B i).card = ∏ u, if u ∈ B i then mid k else 1 := by
    rw [← prod_filter,show univ.filter (· ∈ B i) = B i by ext; simp,prod_const]
  rw [prod_congr rfl (fun i _ => h i),Finset.prod_comm]
  refine prod_congr rfl fun u _ => ?_
  rw [← prod_filter,prod_const,← card_mid hA f n u hk]

theorem all_mid (hA : Network A) (f : ℕ → S) (n : ℕ) :
    ∏ i ∈ range n, part A f (i+1) = ∏ u, bill f u (contacts A f n u) := by
  unfold part bill
  rw [Finset.prod_comm,Finset.prod_comm (s := univ)]
  exact prod_congr rfl fun _ hk => total_mid hA f n (gap_pos hk)

end Sweep.Geo
