module

public import Sweep.PinHarmonic

/-! # Energy paid at free switches and terminal marks -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Wind.Resolvent
set_option synthInstance.maxSize 512

variable {α : Type} [Fintype α] {f g : Perm α} {x y z a b : α}
  {B P C : Finset α} {q d : α → ℝ}

variable {ι : Type} [Fintype ι] [DecidableEq ι] (D : Switches ι α)
  {i : ι} {c : Toss ι}

def entering (B : Finset α) (P : Finset α) (q : α → ℝ) (z : α) :=
  cut P (field D B P q) z + q z

def bill (B : Finset α) (P : Finset α) (q : α → ℝ) (i : ι) :=
  if D.left i ∈ B ∧ D.right i ∈ B then
    (entering D B P q (D.left i) - entering D B P q (D.right i)) ^ 2 / 2 else 0

def heat (B : Finset α) (P : Finset α) (q : α → ℝ) := ∑ i, bill D B P q i

theorem bill_nonneg (B : Finset α) (P : Finset α) (q : α → ℝ) (i : ι) :
    0 ≤ bill D B P q i := by
  unfold bill
  split <;> positivity

theorem heat_nonneg (B : Finset α) (P : Finset α) (q : α → ℝ) :
    0 ≤ heat D B P q := sum_nonneg fun i _ => bill_nonneg _ _ _ _ i

theorem switch_gap (hl : D.left i ∈ B) (hr : D.right i ∈ B) (P : Finset α) (q : α → ℝ) :
    (entering D B P q (D.left i) - entering D B P q (D.right i)) ^ 2 =
      2 * bill D B P q i := by
  rw [bill,ite_eq_left (And.intro hl hr)]
  ring

theorem idle_gate (hb : D.Built) (hc : mesh (D.run c) P = B)
    (q : α → ℝ) (hz : z ∈ B)
    (hu : z = D.left i ∨ z = D.right i) (hn : ¬ (D.left i ∈ B ∧ D.right i ∈ B)) :
    field D B P q (D.run c z) = entering D B P q z := by
  refine single_law D hb hc q hz fun j hj => ?_
  rcases hu with rfl|rfl <;> rcases hj with h|h
  · rwa [← hb.first h]
  · exact (hb.separate _ _ h).elim
  · exact (hb.separate _ _ h.symm).elim
  rwa [← hb.second h]

theorem gate_change (hb : D.Built) (hc : mesh (D.run c) P = B)
    (q : α → ℝ) (hz : z ∈ B) (hu : z = D.left i ∨ z = D.right i) :
    (entering D B P q z - field D B P q (D.run c z)) ^ 2 ≤ bill D B P q i := by
  by_cases h : D.left i ∈ B ∧ D.right i ∈ B
  · obtain ⟨hl,hr⟩ := switch_law D hb hc h.1 h.2 q
    have := switch_gap D h.1 h.2 P q
    unfold entering at *
    rcases hu with rfl|rfl <;> (first | rw [hl] | rw [hr]) <;>
      linarith only [this,bill_nonneg D B P q i]
  rw [idle_gate D hb hc q hz hu h,sub_self,zero_pow (by decide)]
  exact bill_nonneg D B P q i

def dropAt (B : Finset α) (P : Finset α) (q : α → ℝ) (c : Toss ι) (z : α) :=
  if z ∈ B then entering D B P q z ^ 2 - field D B P q (D.run c z) ^ 2 else 0

theorem gate_drop (hb : D.Built) (hc : mesh (D.run c) P = B)
    (q : α → ℝ) (i : ι) :
    dropAt D B P q c (D.left i) + dropAt D B P q c (D.right i) = bill D B P q i := by
  by_cases h : D.left i ∈ B ∧ D.right i ∈ B
  · obtain ⟨hl,hr⟩ := switch_law D hb hc h.1 h.2 q
    rw [dropAt,dropAt,ite_eq_left h.1,ite_eq_left h.2,hl,hr,bill,ite_eq_left h]
    unfold entering
    ring
  have hu (z : α) (hz : z = D.left i ∨ z = D.right i) : dropAt D B P q c z = 0 := by
    unfold dropAt
    split
    next hv => rw [idle_gate D hb hc q hv hz h,sub_self]
    rfl
  rw [hu _ (.inl rfl),hu _ (.inr rfl),bill,ite_eq_right h,zero_add]

def energy (B P : Finset α) (q : α → ℝ) :=
  heat D B P q + ∑ z ∈ P, field D B P q z ^ 2

theorem energy_nonneg (B P : Finset α) (q : α → ℝ) : 0 ≤ energy D B P q :=
  add_nonneg (heat_nonneg _ _ _ _) (sum_nonneg fun _ _ => sq_nonneg _)

theorem energy_formula (hb : D.Built) (hc : mesh (D.run c) P = B) (q : α → ℝ) :
    energy D B P q =
      ∑ z ∈ B, (2 * q z * cut P (field D B P q) z + q z ^ 2) := by
  have hp : P ⊆ B := hc ▸ marked _ _
  have ht : ∀ z, (∀ i, z ≠ D.left i) → (∀ i, z ≠ D.right i) → dropAt D B P q c z = 0 := by
    intro z hl hr
    unfold dropAt
    split
    next hz =>
      rw [unbranched D hc q hz (fun a _ => hb.other z hl hr a c),entering,sub_self]
    rfl
  rw [energy,heat,sum_congr rfl (fun i _ => (gate_drop D hb hc q i).symm),sum_inputs D hb _ ht]
  unfold dropAt
  rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_sub_distrib,
    rotate hc (fun z => field D B P q z ^ 2),← sum_sub_distrib,
    ← cut_square hp,← sum_add_distrib]
  exact sum_congr rfl fun z _ => by unfold entering; ring

end Mott.Wind.Resolvent
