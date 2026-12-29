module

public import Sweep.ThreadStep

/-! # Summing over a specified cycle length without a volume loss -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep

variable {L n : ℕ} {v g : ℝ}

namespace Kernel


variable {b c C : ℝ} {i k : Label L} {w u : Label L → ℝ}
  {σ τ : Perm L} {K : Matrix (Site L) (Site L) ℝ}

theorem term_bound (n : ℕ) (i : Label L) (hb : 0 ≤ b) (hv : 0 ≤ v) (hc : 0 ≤ c)
    (hK : Small K C) (hC : 0 ≤ C) :
    (∑ σ, term (n+1) b v c i K σ) ≤
      Real.exp ((2*b+6*c)*((n+1:ℕ):ℝ)) * C * ∑ σ, sewn b (fun _ : Label L => v) σ := by
  induction n generalizing i K C with
  | zero =>
    simp only [Nat.zero_add,Nat.cast_one,mul_one,mul_sum]
    exact sum_le_sum fun σ _ => singleton_term i hb hv hc hK hC σ
  | succ n ih =>
    have hp : 0 < ((L^3:ℕ):ℝ) := Nat.cast_pos.mpr (Fin.pos i)
    let M := singleHeat L c * K
    have hm : Small M (Real.exp (6*c)*C) := (Small.single hc).mul hK hC
    apply le_of_mul_le_mul_left _ hp
    rw [← (release i).sum_comp,Fintype.sum_prod_type,mul_sum]
    conv_rhs =>
      lhs; rw [← Fintype.card_fin (L^3)]
    conv_rhs => rw [← nsmul_eq_mul,← card_univ,← sum_const]
    refine sum_le_sum fun k _ => ?_
    have h : (∑ τ : lock i, term (n+1) b v c k M τ.val) ≤ ∑ σ, term (n+1) b v c k M σ := by
      have ee : ∀ τ, τ ∈ (univ : Finset (Perm L)).filter (fun τ => τ i = i) ↔ τ ∈ lock i := by
        intro τ; rw [mem_filter]; exact and_iff_right (mem_univ _)
      rw [← sum_subtype _ ee (term (n+1) b v c k M)]
      exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun σ _ _ => term_pos _ b hv hc _ hm σ)
    rw [mul_sum]
    refine le_trans (sum_le_sum fun τ _ => shorten n i k (locked τ) hb hv hc hK hC) ?_
    rw [← mul_sum]
    refine le_trans (mul_le_mul_of_nonneg_left
      (h.trans (ih k hm (mul_nonneg (Real.exp_pos _).le hC))) (Real.exp_pos _).le) ?_
    conv_rhs => rw [Nat.cast_succ, mul_add, mul_one, Real.exp_add,Real.exp_add (2*b)]
    exact le_of_eq (by ring)

theorem full_bound (n : ℕ) (i : Label L) (hb : 0 ≤ b) (hv : 0 ≤ v) (hc : 0 ≤ c) :
    (∑ σ : Perm L, if (orbit σ i).card = n then sewn b (changed v c (orbit σ i)) σ else 0) ≤
      Real.exp ((2*b+6*c)*n) * ∑ σ, sewn b (fun _ : Label L => v) σ := by
  cases n with
  | zero =>
    have hn (σ : Perm L) : (orbit σ i).card ≠ 0 :=
      (card_pos.mpr ⟨i,Mott.orbit_self σ i⟩).ne'
    simp only [ite_eq_right (hn _),sum_const_zero]
    exact mul_nonneg (Real.exp_pos _).le (sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
      heat_pos (cloud_off b (fun _ => hv)) _ _)
  | succ n =>
    simpa only [term,thread_one,mul_one] using term_bound n i hb hv hc (Small.unit L) zero_le_one

end Kernel
end Sweep
