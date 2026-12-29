module

public import Sweep.LacePacket

/-! # Counting repeated pins in the two current insertions -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Wind.Resolvent.Lace
set_option synthInstance.maxSize 512

variable {α : Type} {x y z a b : α} {T P : Finset α}
  {q l : α → ℝ} {d n : ℕ} {δ : ℝ}


def base (n : ℕ) := (n+2:ℝ)⁻¹

def excess (n : ℕ) := (n+1:ℝ)⁻¹ - base n

theorem base_unit (n : ℕ) : base n ∈ Set.Icc (0:ℝ) 1 :=
  ⟨by unfold base; positivity,
    inv_le_one_of_one_le₀ (one_le_two.trans (le_add_of_nonneg_left (by positivity)))⟩

theorem excess_unit (n : ℕ) : excess n ∈ Set.Icc (0:ℝ) 1 := by
  refine ⟨sub_nonneg.mpr (by unfold base; gcongr; exact one_le_two),
    (sub_le_self _ (base_unit n).1).trans ?_⟩
  exact inv_le_one_of_one_le₀ (le_add_of_nonneg_left (by positivity))

def simple (T : Finset α) (x y : α) :=
  base T.card + excess T.card * (flag (x = y) + flag (x ∈ T) + flag (y ∈ T))

def actual (T : Finset α) (x y : α) := ((insert x (insert y T)).card:ℝ)⁻¹

theorem simple_eq (hx : x ∉ T) : actual T x y = simple T x y := by
  unfold actual simple excess base
  rw [flag_zero hx]
  by_cases h : x = y
  · subst y
    rw [flag_one rfl,flag_zero hx,insert_idem,card_insert_of_notMem hx,Nat.cast_succ]; ring
  rw [flag_zero h]
  by_cases hy : y ∈ T
  · rw [flag_one hy,insert_eq_of_mem hy,card_insert_of_notMem hx,Nat.cast_succ]; ring
  rw [flag_zero hy,card_insert_of_notMem (show x ∉ insert y T by simp [h,hx]),
    card_insert_of_notMem hy,Nat.cast_succ,Nat.cast_succ]
  ring_nf

theorem simple_eq_right (hy : y ∉ T) : actual T x y = simple T x y := by
  rw [actual,insert_comm,← actual,simple_eq hy,simple,simple,eq_comm (a := y)]
  ring

theorem count_error (T : Finset α) (q : α → ℝ) (x y : α) :
    |q x * q y * actual T x y - q x * q y * simple T x y| ≤
      4 * (flag (x ∈ T) * flag (y ∈ T)) * (q x^2 + q y^2) := by
  by_cases hx : x ∈ T
  swap; · rw [simple_eq hx,sub_self,abs_zero,flag_zero hx]; simp
  by_cases hy : y ∈ T
  swap; · rw [simple_eq_right hy,sub_self,abs_zero,flag_zero hy]; simp
  rw [flag_one hx,flag_one hy,one_mul,mul_one,← mul_sub,abs_mul,mul_comm 4]
  have hc : 1 ≤ ((insert x (insert y T)).card:ℝ) := by
    exact_mod_cast card_pos.mpr (insert_nonempty x (insert y T))
  have ha : actual T x y ≤ 1 := inv_le_one_of_one_le₀ hc
  have ha' : 0 ≤ actual T x y := by unfold actual; positivity
  have h : |actual T x y - simple T x y| ≤ 4 := by
    rw [simple,flag_one hx,flag_one hy]
    have hi : excess T.card * (flag (x = y) + 1 + 1) ≤ 1 * (1+1+1) :=
      mul_le_mul (excess_unit _).2 (by linarith only [(flag_unit (x = y)).2])
        (by have := flag_nonneg (x = y); positivity) zero_le_one
    have hj := mul_nonneg (excess_unit T.card).1
      (show 0 ≤ flag (x = y) + 1 + 1 by have := flag_nonneg (x = y); positivity)
    rw [abs_le]
    constructor <;> linarith only [ha,ha',hi,hj,(base_unit T.card).1,(base_unit T.card).2]
  have hm : |q x * q y| ≤ q x ^ 2 + q y ^ 2 := by
    simpa [abs_mul] using young_pair zero_lt_one (q x) (q y)
  exact mul_le_mul hm h (abs_nonneg _) (by positivity)

end Mott.Wind.Resolvent.Lace
