module

public import Sweep.LaceToken

/-! # Costs of a short segment and of a change in two recorded winding charges -/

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


def shortPair (f : Perm α) (P : Finset α) (n : ℕ) (q : α → ℝ) (a b : α) :=
  earlyPower f P n q a + earlyPower f P n q b

theorem short_pos (f : Perm α) (P : Finset α) (n : ℕ) (q : α → ℝ) (a b : α) :
    0 ≤ shortPair f P n q a b :=
  add_nonneg (mul_nonneg (flag_nonneg _) (sq_nonneg _))
    (mul_nonneg (flag_nonneg _) (sq_nonneg _))

theorem product_le (f : Perm α) (P : Finset α) (q : α → ℝ) (a b : α) :
    |arc f P q a * arc f P q b| ≤ arcCost f P q a b := by
  simpa [abs_mul,arcCost] using young_pair zero_lt_one (arc f P q a) (arc f P q b)

theorem stop_witness {u : Fin d → P} (hx : x ∈ witnesses u a b)
    (he : 0 < e) {h t j : ℝ} (ht : 0 ≤ t) (ht' : t ≤ h)
    (hl : j ≤ t) (hh : ¬ Reach f P x n → x ∈ tokens u → j = 0) (q : α → ℝ) :
    flag (¬ Reach f P x n) * (t * |arc f P q a * arc f P q b|) ≤
    h * (e * arcCost f P q a b + e⁻¹ * shortPair f P n q a b) + (h-j)*arcCost f P q a b := by
  have hp := ht.trans ht'
  have hi : 0 ≤ arcCost f P q a b := by unfold arcCost; positivity
  have hf := short_pos f P n q a b
  have hn := sub_nonneg.mpr (hl.trans ht')
  by_cases hs : ¬ Reach f P x n
  swap; · rw [flag_zero hs,zero_mul]; positivity
  rw [flag_one hs,one_mul]
  refine (mul_le_mul_of_nonneg_right ht' (abs_nonneg _)).trans ?_
  rcases mem_insert.mp hx with rfl|hx
  · refine le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left ?_ hp) (mul_nonneg hn hi)
    have h₁ := stop_one he (arc f P q x) (arc f P q b) (¬ Reach f P x n)
    rw [flag_one hs,one_mul,one_mul] at h₁
    unfold arcCost shortPair earlyPower
    rw [flag_one hs,one_mul]
    exact h₁.trans (add_le_add (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left
      (sq_nonneg _)) he.le) (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
      (mul_nonneg (flag_nonneg _) (sq_nonneg _))) (by positivity)))
  rcases mem_insert.mp hx with rfl|hx
  · refine le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left ?_ hp) (mul_nonneg hn hi)
    have h₁ := stop_one he (arc f P q x) (arc f P q a) (¬ Reach f P x n)
    rw [flag_one hs,one_mul,one_mul,mul_comm (arc f P q x)] at h₁
    unfold arcCost shortPair earlyPower
    rw [flag_one hs,one_mul]
    exact h₁.trans (add_le_add (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
      (sq_nonneg _)) he.le) (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left
      (mul_nonneg (flag_nonneg _) (sq_nonneg _))) (by positivity)))
  rw [hh hs hx,sub_zero]
  exact le_add_of_nonneg_of_le (by positivity) (mul_le_mul_of_nonneg_left
    (product_le ..) hp)

theorem switch_product {A B A' B' h t t' j p r : ℝ} (he : 0 < e) (he' : e ≤ 1)
    (hp : 0 ≤ j) (ht : t ∈ Set.Icc j h) (ht' : t' ∈ Set.Icc j h)
    (ha : |A'-A| ≤ |p|+|r|) (hb : |B'-B| ≤ |p|+|r|) :
    |t*(A*B)-t'*(A'*B')| ≤ (h-j+h*e)*(A^2+B^2) + h*(6*e⁻¹*(p^2+r^2)) := by
  have hs : |t-t'| ≤ h-j :=
    abs_le.mpr ⟨by linarith only [ht.1,ht'.2],by linarith only [ht.2,ht'.1]⟩
  have hm : |A*B| ≤ A^2+B^2 := by simpa [abs_mul] using young_pair zero_lt_one A B
  have hn := hp.trans ht'.1
  rw [show t*(A*B)-t'*(A'*B') = (t-t')*(A*B)+t'*(A*B-A'*B') by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul t',abs_of_nonneg hn]
  refine (add_le_add (mul_le_mul hs hm (abs_nonneg _) ((abs_nonneg _).trans hs))
    (mul_le_mul ht'.2 (product_shift he he' ha hb) (abs_nonneg _) (hn.trans ht'.2))).trans_eq ?_
  ring

end Mott.Wind.Resolvent.Lace
