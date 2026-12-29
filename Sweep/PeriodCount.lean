module

public import Sweep.PeriodUniform

/-! # Arbitrarily high spatial tail exponents for the number of compressed slots -/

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

open Patch
variable {p j k R C : ℕ}


def load (x : Root τ L K n m d) := if P.regular x.2 then census x else 0

theorem load_tail (ha : P.access C n) (hk : 1 ≤ k)
    (h : Wide a C m w (k*100000) j) :
    (P.root n).event (fun x => j < P.load x) ≤ 10/(j:ℝ)^(k*1000) := by
  have hj := h.pos
  by_cases ht : P.A.t ≤ j
  · refine le_trans (le_of_eq ?_) (by positivity : (0:ℝ) ≤ 10/(j:ℝ)^(k*1000))
    rw [Weighted.event_flag]
    have he (x : Root τ L K n m d) : ¬j < P.load x := by
      apply not_lt.mpr
      rw [load]
      split
      · rename_i he
        exact (P.count x he).trans (P.hi.boxes.trans ht)
      exact Nat.zero_le _
    simp only [flag_zero (he _),Weighted.eval_const,zero_mul]
  have hs : j^(k*100000) ≤ L := by
    have hx := le_of_not_ge ht
    exact (Nat.pow_le_pow_left (hx.trans P.level) _).trans
      (h.small L (hx.trans (by simpa using P.hi.room_for (i:=1) (by decide))))
  have hd : Decided 5 (τ := τ) (K := K) (n := n) (m := m) (d := d)
      (fun _ _ x => j < census x) := census_decided le_rfl j
  refine ((P.root n).event_mono ?_).trans ((P.transfer_aux ha hd h hs hk le_rfl ?_
    (b := 2/(j:ℝ)^(k*1000)) ?_).trans_eq ?_)
  · intro x _ hx
    exact hx.trans_le (by unfold load; split <;> simp)
  · exact h.base.trans (Nat.le_self_pow (by positivity) _)
  · intro inst T hT h₀
    refine ((T.root n).event_mono (fun x _ hx => (T.hi.boxes.trans h₀).trans_lt hx)).trans
      ((T.many hT).trans ?_)
    rw [Nat.cast_pow,← pow_mul]
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (pow_le_pow_right₀ (Nat.one_le_cast.mpr hj) (by rw [mul_assoc]; gcongr; norm_num))
  rw [← add_div]
  norm_num

end Mott.Scene.Trial
