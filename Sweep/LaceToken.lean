module

public import Sweep.LaceOrder
public import Sweep.CancelTotal

/-! # Products of sampled lengths and their simultaneous variation under a switch -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Wind.Resolvent.Lace
set_option synthInstance.maxSize 512

variable {α : Type} [Fintype α] {f g : Perm α} {x y z a b : α}
  {T P U : Finset α}
open Mott.Marks

variable {q l : α → ℝ} {d n : ℕ} {δ e : ℝ}


def tokens (u : Fin d → P) := univ.image fun i => (u i).val

def witnesses (u : Fin d → P) (x y : α) := insert x (insert y (tokens u))

omit [Fintype α] in
theorem token_subset (u : Fin d → P) : tokens u ⊆ P := by
  intro z hz
  obtain ⟨i,_,rfl⟩ := mem_image.mp hz
  exact (u i).property

omit [Fintype α] in
theorem witness_count (u : Fin d → P) (x y : α) : (witnesses u x y).card ≤ d+2 := by
  have hh : (tokens u).card ≤ d := card_image_le.trans (by simp)
  exact (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans
    (Nat.succ_le_succ hh)))

def ticket (a : α → ℝ) (u : Fin d → P) := ∏ i, a (u i)

omit [Fintype α] in
theorem ticket_le {a b : α → ℝ} (ha : ∀ z ∈ P, 0 ≤ a z) (hb : ∀ z ∈ P, a z ≤ b z)
    (u : Fin d → P) : ticket a u ≤ ticket b u :=
  Finset.prod_le_prod₀ (fun i _ => ha _ (u i).property) (fun i _ => hb _ (u i).property)

omit [Fintype α] in
theorem ticket_pos {a : α → ℝ} (ha : ∀ z ∈ P, 0 ≤ a z) (u : Fin d → P) :
    0 ≤ ticket a u := prod_nonneg fun i _ => ha _ (u i).property

omit [Fintype α] in
theorem ticket_sum (a : α → ℝ) (P : Finset α) (d : ℕ) :
    ∑ u : Fin d → P, ticket a u = (∑ z ∈ P, a z)^d := by
  unfold ticket
  rw [← Fintype.prod_sum (κ := fun _ : Fin d => ↥P) (fun _ z => a z)]
  rw [prod_const,card_univ,Fintype.card_fin,← sum_attach P a,attach_eq_univ]

def premium (f : Perm α) (P : Finset α) (l : α → ℝ) (δ : ℝ) (z : α) :=
  arc f P l z + δ

def reserve (f : Perm α) (P : Finset α) (l : α → ℝ) (n : ℕ) (δ : ℝ) (z : α) :=
  if Reach f P z n then max (arc f P l z - δ) 0 else 0

theorem receipt_pos (hl : ∀ z, 0 ≤ l z) (f : Perm α) (P : Finset α) (z : α) :
    0 ≤ arc f P l z :=
  sum_nonneg fun i _ => by split <;> simp [hl]

theorem reserve_pos (f : Perm α) (P : Finset α) (l : α → ℝ) (n : ℕ) (δ : ℝ) (z : α) :
    0 ≤ reserve f P l n δ z := by unfold reserve; split <;> simp

theorem premium_pos (hl : ∀ z, 0 ≤ l z) (hd : 0 ≤ δ) (f : Perm α) (P : Finset α) (z : α) :
    0 ≤ premium f P l δ z := add_nonneg (receipt_pos hl _ _ _) hd

theorem ticket_range {a : α → ℝ}
    (ha : ∀ z ∈ P, 0 ≤ a z) (hd : ∀ z ∈ P, |a z - arc f P l z| ≤ δ)
    (n : ℕ) (u : Fin d → P) :
    ticket a u ∈ Set.Icc (ticket (reserve f P l n δ) u) (ticket (premium f P l δ) u) := by
  constructor
  · refine ticket_le (fun z _ => reserve_pos ..) (fun z hz => ?_) _
    unfold reserve
    split
    · exact max_le (by linarith only [(abs_le.mp (hd z hz)).1]) (ha _ hz)
    exact ha _ hz
  refine ticket_le ha (fun z hz => ?_) _
  unfold premium
  linarith only [(abs_le.mp (hd z hz)).2]

theorem reserve_stop (u : Fin d → P) (h : z ∈ tokens u) (hs : ¬ Reach f P z n)
    (l : α → ℝ) (δ : ℝ) : ticket (reserve f P l n δ) u = 0 := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp h
  exact prod_eq_zero (mem_univ i) (by simp [reserve,hs])

theorem bounded_signal (hx : x ∈ P) (ha : a ∈ Mott.Marks.start f P n x)
    (hd : 0 ≤ δ) (hl : ∀ i, |l i| ≤ δ) : |signal f P l a| ≤ n*δ := by
  obtain ⟨k,hk,hr,rfl⟩ := start_mem.mp ha
  rw [path_signal hx hr,pathSum]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun i _ => hl _)).trans ?_)
  rw [sum_const,card_range,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) hd

theorem premium_change (he : FlipAt f g a b) (hx : x ∈ P) (hy : y ∈ P) (hn : x ≠ y)
    (ha : a ∈ Mott.Marks.start f P n x) (hb : b ∈ Mott.Marks.start f P n y)
    (hd : 0 ≤ δ) (hl : ∀ i, 0 ≤ l i) (hl' : ∀ i, l i ≤ δ)
    (u : Fin d → P) :
    ticket (arc g P l) u ∈ Set.Icc (ticket (reserve f P l n (2*n*δ)) u)
      (ticket (premium f P l (2*n*δ)) u) := by
  have hh (i) : |l i| ≤ δ := by rw [abs_of_nonneg (hl _)]; exact hl' _
  refine ticket_range (fun i _ => receipt_pos hl _ _ _) (fun i hi => ?_) _ _
  exact (charge_shift he hx hy hn ha hb hi l).trans
    ((add_le_add (bounded_signal hx ha hd hh) (bounded_signal hy hb hd hh)).trans_eq (by ring))

end Mott.Wind.Resolvent.Lace
