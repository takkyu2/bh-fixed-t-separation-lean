module

public import Sweep.GeoPay
public import Sweep.GeoTrial

/-! # Summing the local envelope over all self-avoiding walks -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Sweep.Geo
set_option synthInstance.maxSize 512


variable {S : Type} [DecidableEq S] {A : S → Finset S}

/-- The previous sites are stored in reverse order. -/
def series (A : S → Finset S) : ℕ → S → List S → ℝ
  | 0, _, _ => 1
  | n+1, x, p => ∑ y ∈ A x, if y ∈ x :: p then 0
    else pay A y (x :: p) * series A n y (x :: p)

theorem ratio_pos : 0 < ratio := by norm_num [ratio]
theorem ratio_lt : ratio < 1 := by norm_num [ratio]

variable [AddCommGroup S]

omit [DecidableEq S] in
theorem Frame.prior_inj (F : Frame A) (x : S) : Function.Injective (F.prior x) := by
  intro d e h
  exact vec_injective (F.faithful ((small_vec d).mono (by decide))
    ((small_vec e).mono (by decide)) (sub_right_inj.mp h))

theorem series_le (n : ℕ) (F : Frame A) (x : S) (p : List S)
    (w : List Dir) (a : ℝ) (hr : Rated witness size w a) (hw : w.length ≤ 7)
    (h : p.take 7 = trail F x w) : series A n x p ≤ ratio^n * a := by
  induction n generalizing F x p w a with
  | zero =>
    rw [series,pow_zero,one_mul]
    exact hr.lower verified
  | succ n ih =>
    obtain ⟨f,hf,hadv,hle⟩ := hr.contract verified
    rw [series,← F.backwards x,sum_image (F.prior_inj x).injOn,pow_succ,mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hle (pow_nonneg ratio_pos.le _))
    rw [mul_sum]
    refine sum_le_sum fun d _ => ?_
    split
    next => exact mul_nonneg (pow_nonneg ratio_pos.le _) (mul_nonneg (score_nonneg _ _) (hf d))
    next he =>
      have ht : (x :: p).take 8 = x :: trail F x w := by rw [List.take_succ_cons,h]
      have heq : score w d = pay A (F.prior x d) (x :: p) := by
        rw [← pay_take,ht]
        exact score_eq F x hw (by rw [← ht]; exact fun hh => he (List.mem_of_mem_take hh))
      have hp := pay_pos A (F.prior x d) (x :: p)
      have hh := hadv d (ne_of_eq_of_ne heq hp.ne')
      have hlen : (advance d w).length ≤ 7 := by simp [advance]
      have hstep : (x :: p).take 7 = trail (F.change d) (F.prior x d) (advance d w) := by
        rw [trail_advance,← ht,List.take_take]; rfl
      rw [heq,mul_left_comm]
      exact mul_le_mul_of_nonneg_left (ih _ _ _ _ _ hh hlen hstep) hp.le

def initialCost : ℝ := 1610826746

theorem start : Rated witness size [] initialCost := by
  exact ⟨0,by decide,by decide +kernel,by
    have h : (witness 0).value = 1610826746 := by decide +kernel
    rw [h]; norm_num [initialCost]⟩

theorem geometric (F : Frame A) (x : S) (n : ℕ) :
    series A n x [] ≤ initialCost * ratio^n := by
  rw [mul_comm]
  exact series_le n F x [] [] _ start (by decide) rfl

end Sweep.Geo
