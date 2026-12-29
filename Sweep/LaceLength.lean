module

public import Sweep.LacePacket
public import Sweep.EarlyMean

/-! # Mass of the enlarged length samples and the loss at their stopping times -/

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


def width (f : Perm α) (P : Finset α) (l : α → ℝ) (n : ℕ) (δ : ℝ) :=
  ∑ x ∈ P, premium f P l (2*n*δ) x

def floorMass (f : Perm α) (P : Finset α) (l : α → ℝ) (n : ℕ) (δ : ℝ) :=
  ∑ x ∈ P, reserve f P l n (2*n*δ) x

theorem width_eq (f : Perm α) (P : Finset α) (l : α → ℝ) (n : ℕ) (δ : ℝ) :
    width f P l n δ = flow l (mesh f P) + P.card * (2*n*δ) := by
  rw [width]; simp only [premium,sum_add_distrib,sum_arcs,sum_const,nsmul_eq_mul]

theorem brief_charge (hx : x ∈ P) (hs : ¬collision f P n) (he : ¬ Reach f P x n)
    (hd : 0 ≤ δ) (hl : ∀ i, 0 ≤ l i) (hl' : ∀ i, l i ≤ δ) : arc f P l x ≤ n*δ := by
  unfold Reach at he
  push Not at he
  obtain ⟨k,hk,hn,hm⟩ := he
  have ht : (f^k) x = x := by
    obtain _|k := k
    · rfl
    by_contra hh
    exact hs ⟨x,hx,k,hn,hm,Ne.symm hh⟩
  have hu : #(loop f x) ≤ n := (card_le_card (loop_walk hk ht)).trans
    (card_image_le.trans ((card_range _).trans_le hn))
  have hv : arc f P l x ≤ flow l (mesh f P ∩ loop f x) := by
    rw [← sum_arcs_inside (listed f x)]
    have hv := single_le_sum (f := fun y => arc f P l y * flag (y ∈ loop f x))
      (fun y _ => mul_nonneg (receipt_pos hl _ _ _) (flag_nonneg _)) hx
    rwa [flag_one (own f x),mul_one] at hv
  refine hv.trans ((sum_le_sum (fun i _ => hl' i)).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr ((card_le_card inter_subset_right).trans hu)) hd

theorem mass_gap (hl : ∀ i, 0 ≤ l i) (hl' : ∀ i, l i ≤ δ) (hd : 0 ≤ δ)
    (hm : flow l univ ≤ 1) (f : Perm α) (P : Finset α) (n : ℕ) :
    width f P l n δ - floorMass f P l n δ ≤
      4*P.card*n*δ + flag (collision f P n) := by
  by_cases h : collision f P n
  · have hh : 0 ≤ floorMass f P l n δ := sum_nonneg fun _ _ => reserve_pos ..
    rw [width_eq,flag_one h]
    linarith only [hh,(flow_unit hl hm (mesh f P)).2,
      show (0:ℝ) ≤ P.card * n * δ by positivity]
  have ht (x : α) (hx : x ∈ P) : arc f P l x - 2*n*δ ≤ reserve f P l n (2*n*δ) x := by
    unfold reserve
    split
    · exact le_max_left _ _
    rename_i hn
    linarith only [brief_charge hx h hn hd hl hl',show (0:ℝ) ≤ n*δ by positivity]
  have hh := sum_le_sum ht
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,sum_arcs] at hh
  rw [width_eq,flag_zero h,floorMass]
  linarith only [hh]

theorem powers {a b : ℝ} (ha : 0 ≤ a) (hb : a ≤ b) (hc : b ≤ 2) (d : ℕ) :
    b^d-a^d ≤ d * (2:ℝ)^d * (b-a) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have ht := pow_le_pow_left₀ (ha.trans hb) hc d
    have h₁ := mul_le_mul_of_nonneg_right ht (sub_nonneg.mpr hb)
    have h₂ := mul_le_mul (hb.trans hc) ih (sub_nonneg.mpr (pow_le_pow_left₀ ha hb d)) zero_le_two
    rw [pow_succ,pow_succ,pow_succ,Nat.cast_succ]
    linarith only [h₁,h₂,show 0 ≤ (2:ℝ)^d*(b-a) by have := sub_nonneg.mpr hb; positivity]

def scale (d : ℕ) := (d+1:ℝ)*2^d

theorem scale_ge (d : ℕ) : 1 ≤ scale d :=
  one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_left (Nat.cast_nonneg _))
    (one_le_pow₀ one_le_two)

theorem sample_mass (hl : ∀ i, 0 ≤ l i) (hl' : ∀ i, l i ≤ δ) (hd : 0 ≤ δ)
    (hm : flow l univ ≤ 1) {b : ℝ} (hp : (P.card:ℝ) ≤ b) (hc : b*(2*n*δ) ≤ 1)
    (f : Perm α) (d : ℕ) :
    (∑ u : Fin d → P, upper f u l n δ) ≤ scale d ∧
    (∑ u : Fin d → P, (upper f u l n δ - lower f u l n δ)) ≤
      scale d * (4*b*n*δ + flag (collision f P n)) := by
  have h₁ : 0 ≤ floorMass f P l n δ := sum_nonneg fun _ _ => reserve_pos ..
  have h₂ : floorMass f P l n δ ≤ width f P l n δ := by
    refine sum_le_sum fun i _ => ?_
    have hh := receipt_pos hl f P i
    unfold reserve premium
    split
    · exact max_le (by linarith only [show (0:ℝ) ≤ 2*n*δ by positivity]) (by positivity)
    positivity
  have h₃ : width f P l n δ ≤ 2 := by
    rw [width_eq]
    linarith only [(flow_unit hl hm (mesh f P)).2,
      (mul_le_mul_of_nonneg_right hp (show (0:ℝ) ≤ 2*n*δ by positivity)).trans hc]
  unfold upper lower scale
  rw [sum_sub_distrib,ticket_sum,ticket_sum]
  constructor
  · exact (pow_le_pow_left₀ (h₁.trans h₂) h₃ d).trans (le_mul_of_one_le_left
      (by positivity) (le_add_of_nonneg_left (Nat.cast_nonneg _)))
  refine (powers h₁ h₂ h₃ d).trans (mul_le_mul
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity))
    ((mass_gap hl hl' hd hm f P n).trans ?_) (sub_nonneg.mpr h₂) (by positivity))
  gcongr

end Mott.Wind.Resolvent.Lace
