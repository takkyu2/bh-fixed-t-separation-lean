module

public import Sweep.LacePacket

/-! # Uniform estimate in the exceptional case of too many marks -/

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


theorem crude_arc (f : Perm α) (P : Finset α) (hq : ∀ i, |q i| ≤ 1) (x : α) :
    |arc f P q x| ≤ Fintype.card α := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hh (u) : |if nextPin f (insert u P) u = x then q u else 0| ≤ 1 := by
    split
    · exact hq u
    norm_num
  refine (sum_le_sum fun u _ => hh u).trans ?_
  rw [sum_const,nsmul_eq_mul,mul_one]
  exact Nat.cast_le.mpr (card_le_univ _)

theorem crude_score (f : Perm α) (hq : ∀ i, |q i| ≤ 1) (hl : ∀ i, 0 ≤ l i)
    (hm : flow l univ ≤ 1) (P : Finset α) (d : ℕ) :
    (∑ u : Fin d → P, ∑ a ∈ P, ∑ b ∈ P, |score l q u a b f|) ≤
    (Fintype.card α:ℝ)^4 := by
  let N : ℝ := Fintype.card α
  have hp : (P.card:ℝ) ≤ N := Nat.cast_le.mpr (card_le_univ _)
  have hn : 0 ≤ N := Nat.cast_nonneg _
  have h₁ (u : Fin d → P) (a b : α) :
      |score l q u a b f| ≤ ticket (arc f P l) u * (N*N) := by
    have ht := ticket_pos (fun i _ => receipt_pos hl f P i) u
    rw [score,abs_mul,abs_of_nonneg ht,abs_mul]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (crude_arc f P hq a)
      (crude_arc f P hq b) (abs_nonneg _) hn) ht
  refine (sum_le_sum (fun u _ => sum_le_sum (fun a _ => sum_le_sum (fun b _ =>
    h₁ u a b)))).trans ?_
  simp only [sum_const,nsmul_eq_mul,← mul_sum,← sum_mul,ticket_sum,sum_arcs]
  obtain ⟨h₂,h₃⟩ := flow_unit hl hm (mesh f P)
  refine le_trans ?_ (show N*(N*((1:ℝ)*(N*N))) ≤ N^4 by exact le_of_eq (by ring))
  gcongr
  exact pow_le_one₀ h₂ h₃

theorem gap_gross (f : Perm α) (hq : ∀ i, |q i| ≤ 1) (hl : ∀ i, 0 ≤ l i)
    (hm : flow l univ ≤ 1) (P : Finset α) (d : ℕ) :
    |packets f P l q d - independent f P l q d| ≤ (Fintype.card α:ℝ)^4 := by
  refine le_trans ?_ (crude_score f hq hl hm P d)
  simp only [packets,independent,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun u _ =>
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ =>
      (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun b _ => ?_)))
  have hc : (1:ℝ) ≤ (witnesses u a b).card := by
    exact_mod_cast card_pos.mpr (insert_nonempty a (insert b (tokens u)))
  rw [div_eq_mul_inv,← mul_sub,abs_mul]
  refine mul_le_of_le_one_right (abs_nonneg _) (abs_sub_le_iff.mpr ?_)
  obtain ⟨h₁,h₂⟩ := flag_unit (linked f (witnesses u a b))
  exact ⟨(sub_le_self _ (by positivity)).trans h₂,
    (sub_le_self _ h₁).trans (inv_le_one_of_one_le₀ hc)⟩

end Mott.Wind.Resolvent.Lace
