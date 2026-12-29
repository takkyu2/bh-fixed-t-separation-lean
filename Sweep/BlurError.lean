module

public import Sweep.BlurClip

/-! # Pointwise error of a bounded local determination of the current -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Scene.Trial
set_option synthInstance.maxSize 512


open Wind Wind.Resolvent Wind.Full Spatial Sweep.Chain Sweep.FilmEnergy
variable {τ : Type} {L M K n m d a : ℕ} [NeZero K] [NeZero L] [NeZero M]
  [Fintype τ] [DecidableEq τ] {s r w : ℝ} {cal : Calendar τ m d}

variable (P : Trial cal s r w a L K)

set_option exponentiation.threshold 5000000

variable {d₀ b j h C : ℕ} [NeZero b] {i : Axis}
variable {t p D : ℕ}


theorem clip_same (x : Root τ L K n m d) (i : Axis) (j c : ℕ)
    (hx : P.regular x.2) (hu : census x ≤ c) (he : ¬mismatch j x) :
    P.field i x = preview j c i x := by
  rw [field,ite_eq_left hx,preview,ite_eq_left hu]
  exact stream_same _ _ x.1 (fun z hz => by by_contra h; exact he ⟨z,hz,h⟩)

theorem clip_error (x : Root τ L K n m d) (i : Axis) (j : ℕ) {c : ℕ} (hc : 0 < c) :
    (P.field i x - preview j c i x)^2 ≤
      (P.load x:ℝ)^4 / (c:ℝ)^2 + 4 * (c:ℝ)^2 * (flag (mismatch j x) + flag (¬P.regular x.2)) := by
  have h₁ := P.field_size i x
  have h₂ := preview_bounded j c i x
  have hn := flag_nonneg (mismatch j x)
  have hm := flag_nonneg (¬P.regular x.2)
  by_cases hl : P.load x ≤ c
  · have hv : |P.field i x| ≤ c := h₁.trans (Nat.cast_le.mpr hl)
    by_cases he : mismatch j x ∨ ¬P.regular x.2
    · have ht : 1 ≤ flag (mismatch j x) + flag (¬P.regular x.2) := by
        rcases he with he|he
        · rw [flag_one he]; exact le_add_of_nonneg_right hm
        rw [flag_one he]; exact le_add_of_nonneg_left hn
      refine le_add_of_nonneg_of_le (by positivity)
        (le_trans ?_ (le_mul_of_one_le_right (by positivity) ht))
      rw [← sq_abs]
      exact (pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans
        (add_le_add hv h₂)) 2).trans_eq (by ring)
    obtain ⟨he',hx⟩ := not_or.mp he
    have hr := not_not.mp hx
    rw [load,ite_eq_left hr] at hl
    rw [P.clip_same x i j c hr hl he',sub_self]
    norm_num
    positivity
  have hr : P.regular x.2 := by
    by_contra he
    simp [load,he] at hl
  have hh := lt_of_not_ge hl
  have h₃ : ¬census x ≤ c := by simpa only [load,ite_eq_left hr] using hl
  rw [preview,ite_eq_right h₃,sub_zero,← sq_abs]
  refine le_add_of_le_of_nonneg ?_ (by positivity)
  rw [le_div_iff₀ (by positivity),show 4 = 2+2 by decide,pow_add]
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) h₁ _)
    (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr hh.le) _) (by positivity) (by positivity)

end Mott.Scene.Trial
