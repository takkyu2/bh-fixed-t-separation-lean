module

public import Sweep.JointModes

/-! # Exact coefficient of a marked cycle and a prescribed momentum -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep

variable {L n : ℕ} {v g : ℝ}

namespace Bose

variable {X : Type} [Fintype X] {w : X → ℝ} {m j : ℕ}


theorem root_zero (w : X → ℝ) (i : Fin n) (a : X) : rootMass w i 0 a = 0 := by
  simp [rootMass,restricted,(number_pos _ i).ne']

theorem reduce_root (w : X → ℝ) (m : ℕ) (a : X) (i : Fin (n+1)) :
    rootMass w i (m+1) a =
      (if m = 0 then w a * n.factorial * coeff w n else 0) +
        ∑ k : Fin n, w a * rootMass w k m a := by
  rw [root_move w i 0]
  conv_lhs =>
    rw [rootMass,← Equiv.sum_comp Equiv.Perm.decomposeFin.symm,Fintype.sum_prod_type,
      Fin.sum_univ_succ]
  let e := Fin.consEquiv (fun _ : Fin (n+1) => X)
  have hs (p : Fin (n+1)) (σ : SnX n) :
      (∑ x, restricted w 0 (m+1) a (Equiv.Perm.decomposeFin.symm (p,σ)) x) =
      ∑ b : X, ∑ x : Fin n → X, restricted w 0 (m+1) a (first p σ) (Fin.cons b x) := by
    rw [← Equiv.sum_comp e,Fintype.sum_prod_type]; rfl
  simp only [hs,restricted_fix,restricted_insert,← ite_sum_zero,Fintype.sum_ite_eq']
  congr 1
  · by_cases hm : m = 0
    · simp only [hm,↓reduceIte,← mul_sum,coeff]
      have h : (n.factorial:ℝ) ≠ 0 := by positivity
      field_simp
    simp [hm]
  simp only [rootMass,mul_sum]

theorem root_formula (w : X → ℝ) (a : X) (i : Fin n) (hm : m < n) :
    rootMass w i (m+1) a =
      (n-1).factorial * w a ^ (m+1) * coeff w (n-(m+1)) := by
  induction m generalizing n with
  | zero =>
    cases n with
    | zero => omega
    | succ n =>
      rw [reduce_root]
      simp [root_zero,mul_comm]
  | succ m ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [reduce_root]
      have h : m < n := by omega
      simp only [Nat.succ_ne_zero,↓reduceIte,zero_add,ih _ h,sum_const,card_univ,
        Fintype.card_fin,nsmul_eq_mul,Nat.sub_zero,Nat.succ_sub_succ_eq_sub]
      have hn : n.factorial = n*(n-1).factorial := by
        conv_lhs => rw [show n = (n-1)+1 by omega,Nat.factorial_succ]
        rw [Nat.sub_add_cancel (by omega)]
      rw [hn,Nat.cast_mul,pow_succ (w a) (m+1)]
      ring

end Bose
end Sweep
