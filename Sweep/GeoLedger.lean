module

public import Sweep.GeoCost

/-! # A checked integer row gives a positive contracting potential -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Sweep.Geo
set_option synthInstance.maxSize 512


def ratio : ℝ := 9999 / 10000

def score (w : List Dir) (d : Dir) : ℝ := (price w d : ℝ) / denominator

theorem denom : 0 < denominator := by unfold denominator unit; positivity

theorem sum_six (f : Dir → ℕ) : ∑ i, f i = six f := by
  rw [Fin.sum_univ_six]
  rfl

theorem score_nonneg (w : List Dir) (d : Dir) : 0 ≤ score w d := by
  unfold score
  positivity

def Rated (t : Table) (n : ℕ) (w : List Dir) (a : ℝ) : Prop :=
  ∃ i < n, (t i).word = w ∧ ((t i).value:ℝ) = a

variable {t : Table} {n i : ℕ} {w : List Dir} {a : ℝ}

theorem credit (h : checkRow t n i = true) :
    0 < (t i).value ∧
    10000 * ∑ d, debit t n (t i) d ≤ 9999 * denominator * (t i).value := by
  simpa only [checkRow,Bool.and_eq_true,decide_eq_true_eq,sum_six] using h

theorem afford (h : checkRow t n i = true) {d : Dir}
    (hp : price (t i).word d ≠ 0) :
    (t i).jump d < n ∧ (t ((t i).jump d)).word = advance d (t i).word := by
  obtain ⟨ha,hb⟩ := credit h
  have h₁ := single_le_sum (f := debit t n (t i)) (fun _ _ => Nat.zero_le _) (mem_univ d)
  by_contra he
  have he' : (decide ((t i).jump d < n) &&
      ((t ((t i).jump d)).word == advance d (t i).word)) = false := by
    simpa using he
  have h₀ := Nat.mul_pos denom ha
  have hi : debit t n (t i) d = denominator * (t i).value := by
    simp only [debit,beq_eq_false_iff_ne.mpr hp,he',Bool.false_eq_true,ite_false]
  rw [hi] at h₁
  rw [mul_assoc] at hb
  omega

theorem debit_eq (h : checkRow t n i = true) (d : Dir) :
    debit t n (t i) d = price (t i).word d * (t ((t i).jump d)).value := by
  by_cases he : price (t i).word d = 0
  · simp [debit,he]
  obtain ⟨h₁,h₂⟩ := afford h he
  simp [debit,he,h₁,h₂]

theorem Rated.lower (hw : Rated t n w a) (ht : ∀ i < n, checkRow t n i = true) :
    1 ≤ a := by
  obtain ⟨i,hi,rfl,rfl⟩ := hw
  exact_mod_cast (credit (ht i hi)).1

theorem Rated.contract (hw : Rated t n w a) (ht : ∀ i < n, checkRow t n i = true) :
    ∃ f : Dir → ℝ, (∀ d, 0 ≤ f d) ∧
      (∀ d, score w d ≠ 0 → Rated t n (advance d w) (f d)) ∧
      ∑ d, score w d * f d ≤ ratio * a := by
  obtain ⟨i,hi,rfl,rfl⟩ := hw
  have h := ht i hi
  refine ⟨fun d => (t ((t i).jump d)).value, fun _ => Nat.cast_nonneg _, ?_, ?_⟩
  · intro d hd
    have hp : price (t i).word d ≠ 0 := by
      intro he
      simp [score,he] at hd
    obtain ⟨h₁,h₂⟩ := afford h hp
    exact ⟨_,h₁,h₂,rfl⟩
  · have hb := (credit h).2
    have he : ∑ d, score (t i).word d * ((t ((t i).jump d)).value : ℝ) =
        (↑(∑ d, debit t n (t i) d) : ℝ) / denominator := by
      rw [Nat.cast_sum,sum_div]
      refine sum_congr rfl fun d _ => ?_
      rw [debit_eq h,Nat.cast_mul,score,div_mul_eq_mul_div]
    rw [he,div_le_iff₀ (by exact_mod_cast denom : (0:ℝ) < denominator)]
    have hc : (10000:ℝ) * ↑(∑ d, debit t n (t i) d) ≤
        9999 * (denominator:ℝ) * (t i).value := by exact_mod_cast hb
    unfold ratio
    linarith only [hc]

end Sweep.Geo
