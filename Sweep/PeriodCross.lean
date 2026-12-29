module

public import Sweep.PeriodSizes

/-! # Transferring local questions to an auxiliary canonical box -/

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


def access (_P : Trial cal s r w a L K) (C n : ℕ) := ∀ (M : ℕ) [NeZero M], C ≤ M → M ≤ L →
  ∃ T : Trial cal s r w a M K, T.paid n

omit [DecidableEq τ] in
theorem transfer (T : Trial cal s r w a M K) {E : Question τ K n m d} (he : Decided R E)
    (h : Wide a C m w p j) (hR : R ≤ j^6006) (hl : j^100000 ≤ L) (hm : j^100000 ≤ M) :
    (P.root n).event (E L) ≤ (T.root n).event (E M) + 8/(j:ℝ)^1000 := by
  have ht := eval_cross P.hr P.hw P.hi.fits.small P.hi.fits.upper cal P.two P.side P.capacity
    P.mesh T.hi.fits.small T.hi.fits.upper T.side T.capacity he.read zero_le_one
    (fun _ _ _ _ => by unfold flag; split <;> norm_num)
    P.domain T.domain h.base h.steps hR h.cost h.film hl hm
  rw [mul_one] at ht
  have hp := h.pos
  rw [← sub_le_iff_le_add',le_div_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)).trans ht

theorem transfer_aux (ha : P.access C n) {E : Question τ K n m d} (he : Decided R E)
    (h : Wide a C m w p j) (hs : j^p ≤ L) (h₁ : 0 < k) (h₂ : k*100000 ≤ p)
    (hR : R ≤ j^(k*6006)) {b : ℝ}
    (hb : ∀ [NeZero (j^p)] (T : Trial cal s r w a (j^p) K), T.paid n → T.A.t ≤ j →
      (T.root n).event (E (j^p)) ≤ b) :
    (P.root n).event (E L) ≤ b + 8/(j:ℝ)^(k*1000) := by
  have hp := h.pos
  have hp' : p ≠ 0 := (lt_of_lt_of_le (Nat.mul_pos h₁ (by decide)) h₂).ne'
  let : NeZero (j^p) := ⟨(pow_pos hp p).ne'⟩
  obtain ⟨T,ht⟩ := ha (j^p) (h.first.trans (Nat.le_self_pow hp' _)) hs
  have hs' : (j^k)^100000 ≤ j^p := by rw [← pow_mul]; exact Nat.pow_le_pow_right hp h₂
  rw [pow_mul,← Nat.cast_pow]
  rw [pow_mul] at hR
  exact (P.transfer T he (h.increase (Nat.le_self_pow h₁.ne' _)) hR (hs'.trans hs) hs').trans
    (add_le_add (hb T ht (T.level.trans (h.at_power hp'))) le_rfl)

end Mott.Scene.Trial
