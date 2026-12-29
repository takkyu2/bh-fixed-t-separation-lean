module

public import Sweep.DecoratedStep

/-! # Concatenation of finite film records with unfrozen marked trajectories -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott.Tags
set_option synthInstance.maxSize 512

variable {S A I : Type} [Fintype S] [DecidableEq S] [Fintype A]
  [Fintype I] [DecidableEq I] {p n m k K : ℕ} {R : Record S A}

def run (D : A → Matrix I I ℝ) (u : Fin (n+1) → A) :=
  (List.ofFn fun i => D (u i)).prod

omit [Fintype A] in
theorem run_cons (D : A → Matrix I I ℝ) (a : A) (z : Fin (n+1) → A) :
    run D (Fin.cons a z) = D a * run D z := by
  simp [run,List.ofFn_succ]

omit [Fintype A] in
theorem run_single (D : A → Matrix I I ℝ) (u : Fin 1 → A) : run D u = D (u 0) := by
  simp [run,List.ofFn_succ]

omit [DecidableEq S] [Fintype A] in
theorem decorated_sum (h : R.Preserves) (D : A → Matrix I I ℝ)
    (u v : Occ S p) (i j : I) (a : A) (z : Fin (n+1) → A) :
    (∑ l, ∑ w : Occ S p, R.part u w a * D a i l *
      ((R.block n).part w v z * run D z l j)) =
      (R.block (n+1)).part u v (Fin.cons a z) * run D (Fin.cons a z) i j := by
  rw [run_cons,Matrix.mul_apply,mul_sum]
  have he : (∑ w, R.part u w a * (R.block n).part w v z) =
      (R.block (n+1)).part u v (Fin.cons a z) := Record.join_sum h u v a z
  refine sum_congr rfl fun l _ => ?_
  rw [← he,sum_mul]
  exact sum_congr rfl fun _ _ => by ring

omit [DecidableEq S] in
theorem decorate_pow (h : R.Preserves) (D : A → Matrix I I ℝ) (n p : ℕ) :
    decorate (R.block n) (run D) p = decorate R D p ^ (n+1) := by
  induction n with
  | zero =>
    ext ⟨i,u⟩ ⟨j,v⟩
    rw [pow_one,decorate,decorate,of_apply,of_apply]
    rw [← (Equiv.funUnique (Fin 1) A).symm.sum_comp]
    simp [run_single,Record.part,Record.block,Record.Match]
  | succ n ih =>
    rw [pow_succ',← ih]
    ext ⟨i,u⟩ ⟨j,v⟩
    rw [Matrix.mul_apply,decorate,of_apply,
      ← (Fin.consEquiv (fun _ : Fin (n+2) => A)).sum_comp,Fintype.sum_prod_type]
    simp only [decorate,of_apply,Fin.consEquiv_apply,Fintype.sum_prod_type,sum_mul,mul_sum]
    simp_rw [← decorated_sum h D u v i j]
    rw [sum_comm]
    conv_lhs =>
      arg 2; ext z; rw [sum_comm]
    rw [sum_comm]
    refine sum_congr rfl fun l _ => ?_
    conv_lhs =>
      arg 2; ext z; rw [sum_comm]
    exact sum_comm

end Mott.Tags

