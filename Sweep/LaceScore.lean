module

public import Sweep.LaceCost
public import Sweep.LaceBalance

/-! # Change in a signed length sample with two possibly coincident winding marks -/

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

variable {ι : Type} [Fintype ι] [DecidableEq ι] (D : Switches ι α)
  {c : Toss ι} {Λ : ℝ}
variable {u : Fin d → P} {F : Perm α → ℝ}


def score (l q : α → ℝ) (u : Fin d → P) (a b : α) (f : Perm α) :=
  ticket (arc f P l) u * (arc f P q a * arc f P q b)

def upper (f : Perm α) (u : Fin d → P) (l : α → ℝ) (n : ℕ) (δ : ℝ) :=
  ticket (premium f P l (2*n*δ)) u

def lower (f : Perm α) (u : Fin d → P) (l : α → ℝ) (n : ℕ) (δ : ℝ) :=
  ticket (reserve f P l n (2*n*δ)) u

theorem range_self (hl : ∀ z, 0 ≤ l z) (hd : 0 ≤ δ) (f : Perm α) (n : ℕ) (u : Fin d → P) :
    ticket (arc f P l) u ∈ Set.Icc (lower f u l n δ) (upper f u l n δ) :=
  ticket_range (fun i _ => receipt_pos hl _ _ _) (fun i _ =>
    by rw [sub_self,abs_zero]; positivity) n u

theorem lower_nn (f : Perm α) (u : Fin d → P) (l : α → ℝ) (n : ℕ) (δ : ℝ) :
    0 ≤ lower f u l n δ := ticket_pos (fun _ _ => reserve_pos ..) u

theorem upper_nn (hl : ∀ z, 0 ≤ l z) (hd : 0 ≤ δ) (f : Perm α) (n : ℕ) (u : Fin d → P) :
    0 ≤ upper f u l n δ := ticket_pos (fun _ _ => premium_pos hl (by positivity) _ _ _) u

theorem score_shift (hx : x ∈ P) (hy : y ∈ P) (hne : x ≠ y)
    (ha : a ∈ P) (hb : b ∈ P) (hF : Reverses P x y F)
    (he : 0 < e) (he' : e ≤ 1) (hl : ∀ i, 0 ≤ l i) (hd : 0 ≤ δ) (hl' : ∀ i, l i ≤ δ)
    {v w : α} (hf : FlipAt f g v w)
    (hv : v ∈ Mott.Marks.start f P n x) (hw : w ∈ Mott.Marks.start f P n y)
    (u : Fin d → P) (q : α → ℝ) :
    let H := upper f u l n δ
    let J := lower f u l n δ
    |score l q u a b f * F f + score l q u a b g * F g| ≤
      (H-J+H*e)*arcCost f P q a b + H * (6*e⁻¹*(signal f P q v ^ 2 + signal f P q w ^ 2)) := by
  intro H J
  rw [hF.2 hf (has_arc hx hv) (has_arc hy hw),mul_neg,← sub_eq_add_neg,← sub_mul,abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (hF.1 _)).trans
    (switch_product he he' (lower_nn ..) (range_self hl hd f n u)
      (premium_change hf hx hy hne hv hw hd hl hl' u)
      (charge_shift hf hx hy hne hv hw ha q) (charge_shift hf hx hy hne hv hw hb q))

theorem short_cost (hx : x ∈ P) (hy : y ∈ P) (hn : 0 < n)
    (hu : x ∈ witnesses u a b) (hv : y ∈ witnesses u a b) (hF : Reverses P x y F)
    (he : 0 < e) (hl : ∀ i, 0 ≤ l i) (hd : 0 ≤ δ) {r w : ℝ}
    (hw : |w - reachShare f P n x * reachShare f P n y| ≤ r) (q : α → ℝ) :
    let H := upper f u l n δ
    let J := lower f u l n δ
    |1-w| * |score l q u a b f * F f| ≤
      (H*(r+2*e)+2*(H-J))*arcCost f P q a b + H*(2*e⁻¹*shortPair f P n q a b) := by
  intro H J
  obtain ⟨ht₁,ht₂⟩ := range_self hl hd f n u
  have ht := ticket_pos (fun i (_ : i ∈ P) => receipt_pos hl f P i) u
  rw [abs_mul]
  refine (mul_le_mul (share_error_le hx hy hn hw).2
    (mul_le_of_le_one_right (abs_nonneg _) (hF.1 _)) (by positivity)
    ((abs_nonneg _).trans (share_error_le hx hy hn hw).2)).trans ?_
  rw [score,abs_mul,abs_of_nonneg ht,add_mul,add_mul]
  have h₁ := stop_witness hu he ht ht₂ ht₁ (fun hs hi => reserve_stop u hi hs _ _) q
  have h₂ := stop_witness hv he ht ht₂ ht₁ (fun hs hi => reserve_stop u hi hs _ _) q
  have h₃ := mul_le_mul_of_nonneg_left (mul_le_mul ht₂ (product_le f P q a b)
    (abs_nonneg _) (ht.trans ht₂)) ((abs_nonneg _).trans hw)
  exact (add_le_add (add_le_add h₃ h₁) h₂).trans_eq (by unfold H J; ring)

end Mott.Wind.Resolvent.Lace
