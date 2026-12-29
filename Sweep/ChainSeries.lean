module

public import Sweep.ChainTrace

/-! # A finite expansion of the renewal trace by marked lazy steps -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Sweep.Chain
set_option synthInstance.maxSize 512

variable {X : Type} [Fintype X] {K A : Matrix X X ℝ}
  {x y : X} {u v : X → ℝ} {n m j : ℕ}

variable {R T : Matrix X X ℝ} {d a e w : ℝ} {L Q : ℕ}

def rate (d : ℝ) := 2*d/(1+d)

theorem rate_mem (hd : 1/2 ≤ d) (he : d < 1) : 0 ≤ rate d ∧ rate d < 1 := by
  have hp : 0 < d := by linarith
  rw [rate,div_lt_iff₀ (by positivity)]
  exact ⟨by positivity,by linarith⟩

variable [DecidableEq X]

theorem Renew.expand (h : Renew d K R) (hd : 1/2 ≤ d) :
    R-1 = (rate d / 2) • K + rate d • ((R-1)*slow K) := by
  have hh := h.reverse
  rw [mul_sub,mul_one,mul_smul_comm,sub_eq_iff_eq_add] at hh
  rw [slow,mul_smul_comm,mul_add,mul_one,sub_mul,one_mul]
  ext x y
  have ht := congrArg (fun T : Matrix X X ℝ => T x y) hh
  simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,rate] at ht ⊢
  have h₀ : 0 < 1+d := by linarith
  field_simp
  linarith only [ht]

theorem Renew.recursion (h : Renew d K R) (hd : 1/2 ≤ d) (n : ℕ) (x y : X) :
    ((R-1)*slow K ^ n) x y =
      rate d / 2 * (K * slow K ^ n) x y + rate d * ((R-1)*slow K ^ (n+1)) x y := by
  have he := congrArg (fun T : Matrix X X ℝ => (T*slow K ^ n) x y) (h.expand hd)
  simpa only [add_mul,smul_mul_assoc,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
    mul_assoc,pow_succ'] using he

theorem Renew.series (h : Renew d K R) (hd : 1/2 ≤ d) (n : ℕ) (x y : X) :
    (R-1) x y =
      (∑ j ∈ range n, rate d ^ (j+1) / 2 * (K * slow K ^ j) x y) +
        rate d ^ n * ((R-1)*slow K ^ n) x y := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,pow_succ,ih,h.recursion hd n x y]
    ring

end Sweep.Chain
