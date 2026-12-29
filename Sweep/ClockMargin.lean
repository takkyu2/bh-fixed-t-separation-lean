module

public import Sweep.Remainder

/-! # Arbitrarily small marked remainders down to zero exchange time -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott.Short
set_option synthInstance.maxSize 512


open Sweep.Cluster
variable {S : Type} [Fintype S] [DecidableEq S] {L K p n m : ℕ} {r h w β : ℝ}


variable {d : ℕ} {ε : ℝ}

theorem choose_margin (he : 0 < ε) :
    ∃ d : ℕ, 1 ≤ d ∧ 4 ≤ ε * ((d+1:ℕ):ℝ) ∧
      Real.exp (-(d:ℝ)) ≤ ε * strength^2 := by
  have hp := strength_pos
  obtain ⟨k,hk⟩ := exists_nat_gt (max (4/ε) (1/(ε*strength^2)))
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hk
  rw [div_lt_iff₀ he] at h₁
  rw [div_lt_iff₀ (by positivity)] at h₂
  refine ⟨k+1,by omega,?_,?_⟩
  · push_cast; linarith
  rw [Real.exp_neg,inv_eq_one_div,div_le_iff₀ (Real.exp_pos _),mul_comm]
  exact h₂.le.trans (mul_le_mul_of_nonneg_right
    (by have hz := Real.add_one_le_exp ((k+1:ℕ):ℝ); push_cast at hz ⊢; linarith) (by positivity))

theorem residual_small (he : 0 < ε) (hw : 512 ≤ w) (hr : 0 ≤ r)
    (hr' : r ≤ strength) (h₁ : r ≤ ε * strength^3)
    (h₂ : ((d+1:ℕ):ℝ)*r ≤ ε*strength)
    (h₃ : 4 ≤ ε * ((d+1:ℕ):ℝ)) (h₄ : Real.exp (-(d:ℝ)) ≤ ε*strength^2)
    (ht : 2 * (((m+1:ℕ):ℝ)*w*r^2) ≤ Real.log (9/7)) (hm : d ≤ m) :
    ((m+1:ℕ):ℝ) * Thin.residual m d r + ((d+1:ℕ):ℝ)*7*Thin.intensity m r ≤ ε/2 := by
  let M := ((m+1:ℕ):ℝ)
  let b := ((d+1:ℕ):ℝ)
  have hb : b ≤ M := by unfold b M; exact_mod_cast Nat.succ_le_succ hm
  have hM : 0 < M := by unfold M; positivity
  have hp := strength_pos
  have ht' : M*r^2 ≤ 1 := by
    change 2*(M*w*r^2) ≤ _ at ht
    linarith only [ht,mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ M*r^2),
      Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 9/7)]
  have h₅ : M * Real.exp (-M) ≤ ε := by
    rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
    have hu : M/2 ≤ Real.exp (M/2) := by linarith [Real.add_one_le_exp (M/2)]
    have hu' := pow_le_pow_left₀ (by positivity) hu 2
    rw [sq (Real.exp _),← Real.exp_add,add_halves] at hu'
    have hv : 4 ≤ ε*M := h₃.trans (mul_le_mul_of_nonneg_left hb he.le)
    linarith only [mul_le_mul_of_nonneg_left hu' he.le,mul_le_mul_of_nonneg_right hv hM.le]
  have h₆ : M*(r/strength)^3 ≤ ε := by
    rw [div_pow,← mul_div_assoc,div_le_iff₀ (by positivity)]
    rw [← show M*r^2*r = M*r^3 by ring]
    exact (mul_le_of_le_one_left hr ht').trans h₁
  have h₇ : M*((r/strength)^2*Real.exp (-(d:ℝ))) ≤ ε := by
    rw [div_pow,div_mul_eq_mul_div,← mul_div_assoc,div_le_iff₀ (by positivity),← mul_assoc]
    exact (mul_le_of_le_one_left (Real.exp_pos _).le ht').trans h₄
  have h₈ : b*(r/strength)^2 ≤ ε := by
    rw [div_pow,← mul_div_assoc,div_le_iff₀ (by positivity),sq,sq,← mul_assoc,← mul_assoc]
    exact mul_le_mul h₂ hr' hr (by positivity)
  have h₉ := (mul_le_mul_of_nonneg_right hb (Real.exp_pos (-M)).le).trans h₅
  unfold Thin.intensity Thin.residual
  unfold M b at *
  linarith only [h₅,h₆,h₇,h₈,h₉,he]

theorem uniform_error (he : 0 < ε) :
    ∃ d : ℕ, 1 ≤ d ∧ ∃ δ : ℝ, 0 < δ ∧ δ ≤ strength ∧
      ∀ r, 0 ≤ r → r ≤ δ → ∀ m : ℕ, d ≤ m → ∀ w, 512 ≤ w → w ≤ 1024 →
        2 * (((m+1:ℕ):ℝ)*w*r^2) ≤ Real.log (9/7) →
        ∀ n : ℕ, m ≤ n → Thin.omitted m n d (d+1) r w ≤ ε := by
  obtain ⟨d,hd,h₃,h₄⟩ := choose_margin he
  have hh := strength_pos
  refine ⟨d,hd,min strength (min (ε * strength^3)
    (min (ε*strength / ((d+1:ℕ):ℝ)) (min 1 (ε / 200000000)))),by positivity,min_le_left _ _,?_⟩
  intro r hr hr' m hm w hw hu ht n hn
  simp only [le_min_iff] at hr'
  obtain ⟨hs,h₁,h₂,h₅,h₆⟩ := hr'
  rw [le_div_iff₀ (by positivity),mul_comm] at h₂
  have hb : 12 * ((m+1:ℕ):ℝ)*(w*r)^2*Real.exp 2 / ((n+1:ℕ):ℝ) ≤ ε/2 := by
    rw [div_le_iff₀ (by positivity)]
    have he' : ((m+1:ℕ):ℝ) ≤ ((n+1:ℕ):ℝ) := by exact_mod_cast Nat.succ_le_succ hn
    have hw' : 0 ≤ w := by linarith
    have hx : (w*r)^2 ≤ 1024^2*r := by
      rw [mul_pow]
      exact mul_le_mul (pow_le_pow_left₀ hw' hu _) (by nlinarith) (by positivity) (by positivity)
    calc
      _ ≤ 12 * ((n+1:ℕ):ℝ) * (1024^2*r) * (15/2) := by gcongr; exact exp_two
      _ ≤ _ := by linarith [mul_le_mul_of_nonneg_right h₆ (Nat.cast_nonneg (α := ℝ) (n+1)),
        mul_nonneg he.le (Nat.cast_nonneg (α := ℝ) (n+1))]
  unfold Thin.omitted
  linarith only [hb,residual_small he hw hr hs h₁ h₂ h₃ h₄ ht hm]

end Mott.Short
