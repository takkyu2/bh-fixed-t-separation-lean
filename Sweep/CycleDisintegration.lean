module

public import Sweep.RootedCount

/-! # A rooted cycle leaves precisely the canonical sum on the remaining labels -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Sweep.Loops
set_option synthInstance.maxSize 512

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  {p k n : ℕ}

def countLength (σ : Equiv.Perm X) (j : ℕ) : ℝ :=
  ∑ a, if span σ a = j then (1:ℝ) else 0

theorem left_count (σ : Equiv.Perm X) (hn : Fintype.card X = k+1+p) (v : ℝ) :
    ∑ e : Index (k+1) p ≃ X, ∑ a : X, (if rooted σ a e then (1:ℝ) else 0) * v =
      p.factorial * (v * countLength σ (k+1)) := by
  rw [sum_comm,countLength,mul_sum,mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [← sum_mul,rooted_count _ _ hn]
  split <;> ring

theorem cycle_sum (f : Equiv.Perm X → ℝ) (hn : Fintype.card X = k+1+p) {v : ℝ}
    (hv : ∀ e : Index (k+1) p ≃ X, (∑ τ, f (seamPerm e τ)) / p.factorial = v) :
    (∑ σ, f σ * countLength σ (k+1)) / (Fintype.card X).factorial = v := by
  have hc : Fintype.card (Index (k+1) p) = Fintype.card X := by
    simp [Index,hn]
  have he : Fintype.card (Index (k+1) p ≃ X) = (Fintype.card X).factorial := by
    rw [Fintype.card_equiv (Fintype.equivOfCardEq hc),hc]
  have hf : (0:ℝ) < p.factorial := by positivity
  rw [div_eq_iff (by positivity)]
  apply mul_left_cancel₀ hf.ne'
  rw [mul_sum]
  simp_rw [← left_count _ hn]
  rw [sum_comm]
  simp_rw [placed_sum _ f]
  have hh (e : Index (k+1) p ≃ X) : ∑ τ, f (seamPerm e τ) = v * p.factorial :=
    (div_eq_iff hf.ne').mp (hv e)
  simp_rw [hh]
  rw [sum_const,card_univ,he,nsmul_eq_mul]
  ring

end Sweep.Loops

