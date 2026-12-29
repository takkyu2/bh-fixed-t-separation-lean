module

public import Sweep.ChainCostBound

/-! # An integer radius for both halves of each possible return time -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Sweep.Chain
set_option synthInstance.maxSize 512

variable {X : Type} [Fintype X] {K A : Matrix X X ℝ}
  {x y : X} {u v : X → ℝ} {n m j : ℕ}

variable {L Q : ℕ} [NeZero L] {s : X → Site L} {b : Site L → X}

theorem select_radius (c n : ℕ) {l : ℕ} (hl : 0 < l) (hn : n ≤ (c*l)^2) :
    ∃ r : ℕ, 1 ≤ r ∧ r ≤ l ∧ n ≤ (2*c*r)^2 ∧ (r = 1 ∨ (c*r)^2 ≤ n) := by
  induction l with
  | zero => omega
  | succ l ih =>
    by_cases ht : l = 0
    · subst l
      refine ⟨1,le_rfl,le_rfl,hn.trans (Nat.pow_le_pow_left ?_ 2),Or.inl rfl⟩
      omega
    by_cases he : n ≤ (c*l)^2
    · obtain ⟨r,hr,h,hu,hv⟩ := ih (by omega) he
      exact ⟨r,hr,by omega,hu,hv⟩
    refine ⟨l,by omega,by omega,hn.trans (Nat.pow_le_pow_left ?_ 2),Or.inr (by omega)⟩
    nlinarith only [Nat.mul_le_mul_left c (show l+1 ≤ 2*l by omega)]

theorem window_eq (Q L : ℕ) : window Q L = 768 * Q^2 * L^2 := by
  unfold window cutoff clock
  ring

theorem radius (hn : n ≤ window Q L) :
    ∃ r : ℕ, 1 ≤ r ∧ r ≤ L ∧ Real.sqrt n ≤ 80*Q*(r:ℝ) ∧
      (r = 1 ∨ 2 * (768*Q^2*r^2) ≤ n) := by
  have ht : n ≤ (40*Q*L)^2 := by
    rw [window_eq] at hn
    nlinarith only [hn,Nat.zero_le (Q^2 * L^2)]
  obtain ⟨r,hr,hl,hu,hv⟩ := select_radius (40*Q) n (NeZero.pos L) ht
  refine ⟨r,hr,hl,?_,hv.imp_right fun h' => ?_⟩
  · apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    exact_mod_cast (show n ≤ (80*Q*r)^2 from by convert hu using 1; ring)
  nlinarith only [h',Nat.zero_le (Q^2 * r^2)]

theorem Markov.le_one (hk : Markov K) (x y : X) : K x y ≤ 1 :=
  (single_le_sum (f := K x) (fun z _ => hk.1 x z) (mem_univ y)).trans_eq (hk.2.1 x)

end Sweep.Chain
