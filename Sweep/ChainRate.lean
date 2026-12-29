module

public import Sweep.ChainSeries

/-! # Stability of the principal coefficient on the entire diffusion window -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Sweep.Chain
set_option synthInstance.maxSize 512

variable {X : Type} [Fintype X] {K A : Matrix X X ℝ}
  {x y : X} {u v : X → ℝ} {n m j : ℕ}

variable {R T : Matrix X X ℝ} {d a e w : ℝ} {L Q : ℕ}

def principal (X : Type) [Fintype X] (d : ℝ) := (1+d)/2 * drift X d

theorem rate_bound (hd : 1/2 ≤ d) (he : d < 1) (n : ℕ) :
    1 - (n:ℝ)*(1-d) ≤ rate d ^ n ∧ rate d ^ n ≤ 1 := by
  have hr := rate_mem hd he
  have hu : d ≤ rate d := by
    rw [rate,le_div_iff₀ (by linarith only [hd])]
    nlinarith only [mul_nonneg (by linarith only [hd] : 0 ≤ d) (sub_nonneg.mpr he.le)]
  refine ⟨?_,pow_le_one₀ hr.1 hr.2.le⟩
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,Nat.cast_succ]
    have ht := mul_le_mul_of_nonneg_left hu (pow_nonneg hr.1 n)
    linarith only [ih,ht,mul_le_mul_of_nonneg_right
      (pow_le_one₀ hr.1 hr.2.le (n := n)) (sub_nonneg.mpr he.le)]

theorem drift_error (X : Type) [Fintype X] (hd : 1/2 ≤ d) (he : d < 1) (n : ℕ) :
    |rate d ^ n * drift X d - principal X d| ≤ ((n:ℝ)+1) * unitMass X := by
  have hp : 0 ≤ drift X d := div_nonneg (by unfold unitMass; positivity) (sub_nonneg.mpr he.le)
  have ht : (1-d) * drift X d = unitMass X := mul_div_cancel₀ _ (sub_pos.mpr he).ne'
  obtain ⟨hl,hu⟩ := rate_bound hd he n
  rw [principal,← ht,abs_le]
  constructor <;> linarith only [mul_le_mul_of_nonneg_right hl hp,
    mul_le_mul_of_nonneg_right hu hp,mul_nonneg (sub_nonneg.mpr he.le) hp,
    mul_nonneg (Nat.cast_nonneg n) (mul_nonneg (sub_nonneg.mpr he.le) hp)]

variable [NeZero L] {s : X → Site L} {b : Site L → X}

omit [NeZero L] in
theorem Compare.density (h : Compare K s b Q) :
    (L:ℝ)^3 ≤ Q * (Fintype.card X:ℝ) := by
  simpa only [sum_const,card_univ,nsmul_eq_mul,mul_one,Mott.site_card,Nat.cast_pow]
    using h.2.2.1.sum (fun _ => 1) (fun _ => zero_le_one)

theorem Compare.mass (h : Compare K s b Q) :
    unitMass X ≤ Q / (L:ℝ)^3 := by
  have hl : (0:ℝ) < L := by exact_mod_cast NeZero.pos L
  have hp := lt_of_lt_of_le (pow_pos hl 3) h.density
  have hn : (0:ℝ) < Fintype.card X := pos_of_mul_pos_right hp (Nat.cast_nonneg Q)
  rw [unitMass,inv_le_iff_one_le_mul₀ hn,div_mul_eq_mul_div,le_div_iff₀ (by positivity),one_mul]
  exact h.density

end Sweep.Chain
