module

public import Sweep.SpanRadius

/-! # Uniform moments for the local communication radius of the large component -/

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

variable {u t D : ℕ}


theorem radius_tail (ha : P.access C n) (hp : P.paid n)
    (hk : 1 ≤ k) (h : Wide a C m w (k*5000000) j) :
    (P.root n).event (fun x => j < P.radius x) ≤ 16/(j:ℝ)^(k*950) := by
  have hj := h.pos
  by_cases hu : P.A.t ≤ j
  · have he (x : Root τ L K n m d) : ¬j < P.radius x := not_lt.mpr ((P.radius_le x).trans hu)
    simp only [Weighted.event_flag,flag_zero (he _),Weighted.eval_const,zero_mul]
    positivity
  have hs := P.trial_room h (le_of_not_ge hu)
  have ht := Nat.le_self_pow (show k ≠ 0 by omega) j
  have hw := (h.increase ht).reduce_power (p:=5000000) (by omega)
  have hl : (j^k)^5000000 ≤ L := by rwa [← pow_mul]
  have hd : Decided (j+1+(j^k)^8000+5) (τ:=τ) (K:=K) (n:=n) (m:=m) (d:=d)
      (fun _ _ => searchFails j (j^k)) := readable le_rfl
  have hr : j+1+(j^k)^8000+5 ≤ j^(k*2*6006) := by
    rw [mul_assoc,pow_mul]
    exact Wide.read_room hw.base ht
  have hf := P.transfer_aux ha hd h hs (show 0 < k*2 by omega) (by omega) hr
    (b:=5/((j^k:ℕ):ℝ)^950) (by
      intro inst T hT he
      exact T.search_paid (P.smaller T ha hs) hT he hw ht (by rw [pow_mul]))
  have hc : (j:ℝ)^(k*950) ≤ (j:ℝ)^(k*2*1000) :=
    pow_le_pow_right₀ (Nat.one_le_cast.mpr hj) (by omega)
  rw [Nat.cast_pow,← pow_mul] at hf
  have hg := P.glitch_paid ha hp hw ht hl
  rw [Nat.cast_pow,← pow_mul] at hg
  refine ((P.root n).event_mono ?_).trans (((P.root n).event_or _ _).trans
    ((add_le_add hg (hf.trans (add_le_add le_rfl
      (div_le_div_of_nonneg_left (by norm_num) (by positivity) hc)))).trans_eq ?_))
  · intro x _ hx
    by_cases hh : P.glitch j (j^k) x
    · exact .inl hh
    exact .inr (by
      by_contra he
      exact hx.not_ge (P.radius_min x hj ((P.accurate x hh).mpr he)))
  rw [← add_div,← add_div]
  norm_num

theorem radius_moment (ha : P.access C n) (hp : P.paid n) (k : ℕ)
    (h : Wide a C m w ((k+2)*5000000) j) :
    (P.root n).eval (fun x => (P.radius x:ℝ)^k) ≤ Weighted.tailCap j k 16 :=
  (P.root n).layers (P.normal _) _ h.pos
    (show k+2 ≤ (k+2)*950 by omega) (by norm_num)
    (fun _ hj => P.radius_tail ha hp (by omega) (h.increase hj))

end Mott.Scene.Trial
