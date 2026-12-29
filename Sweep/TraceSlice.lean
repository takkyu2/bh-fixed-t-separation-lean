module

public import Sweep.TraceDouble
public import Mott.ProductLimit

/-! # The product limit for a projected trace and its dyadic subsequence -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep.Current

variable {X : Type} [Fintype X] [DecidableEq X] {A B J P : Matrix X X ℝ} {d : ℝ}


variable (hp : Pᵀ = P) (hd : 0 < d) (he : P * P = d • P)

open scoped Matrix.Norms.Operator

def flow (A : Matrix X X ℝ) (t : ℝ) := exp (t • A)

theorem flow_sym (A : Matrix X X ℝ) (t : ℝ) :
    (flow A t)ᵀ = flow Aᵀ t := by rw [flow,← Matrix.exp_transpose,transpose_smul,flow]

theorem flow_comm (hc : Commute P A) (t : ℝ) : Commute P (flow A t) :=
  (Mott.exp_intertwine (hc.smul_right t).eq.symm).symm

theorem twice_flow (A : Matrix X X ℝ) (t : ℝ) :
    flow A t ^ 2 = flow A (t + t) := by
  rw [flow,sq,← Matrix.exp_add_of_commute _ _ (Commute.refl _),← add_smul,flow]

theorem full_flow (A : Matrix X X ℝ) (n : ℕ) (hn : 0 < n) :
    flow A (1/n) ^ n = exp A := by
  rw [flow,← Matrix.exp_nsmul,← Nat.cast_smul_eq_nsmul ℝ,smul_smul,
    mul_one_div_cancel (by positivity : (n:ℝ) ≠ 0),one_smul]

def dt (k : ℕ) := (1:ℝ) / ((2^k:ℕ):ℝ)

theorem dt_succ (k : ℕ) : dt (k+1) + dt (k+1) = dt k := by
  unfold dt
  push_cast
  rw [pow_succ]
  ring

theorem product_trace [Nonempty X] (P A B : Matrix X X ℝ) :
    Tendsto (fun k : ℕ => trace (P * (flow A (dt k) * flow B (dt k))^(2^k)))
      atTop (𝓝 (trace (P * exp (A+B)))) := by
  have ha : HasDerivAt (flow A) A 0 := by
    simpa [flow] using! hasDerivAt_exp_smul_const A (0:ℝ)
  have hb : HasDerivAt (flow B) B 0 := by
    simpa [flow] using! hasDerivAt_exp_smul_const B (0:ℝ)
  have hd : HasDerivAt (fun t => flow A t * flow B t) (A+B) 0 := by
    simpa [flow,Pi.mul_def] using! ha.mul hb
  have ht := (Mott.product_limit hd (by simp [flow])).comp
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℕ) < 2))
  have hc : Continuous (fun M : Matrix X X ℝ => trace (P * M)) := by
    simp only [trace,diag_apply,Matrix.mul_apply]
    fun_prop
  exact (hc.tendsto _).comp ht

end Sweep.Current
