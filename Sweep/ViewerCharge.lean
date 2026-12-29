module

public import Sweep.ViewerDefect

/-! # First moments for the two kinds of deviation on the common record -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Scene.Trial.Viewer
set_option synthInstance.maxSize 512


open Wind Wind.Resolvent Wind.Full Spatial Sweep.Chain Sweep.FilmEnergy
variable {τ : Type} {L M K n m d a : ℕ} [NeZero K] [NeZero L] [NeZero M]
  [Fintype τ] [DecidableEq τ] {s r w : ℝ} {cal : Calendar τ m d}


open Patch Weighted
set_option exponentiation.threshold 250000000000
variable {P : Trial cal s r w a L K} {Q : Trial cal s r w a M K}
  {R j k t b l : ℕ} {i : Axis} {hl : width R ≤ L} {hm : width R ≤ M}
  {x : Root τ L K n m d} {y : Root τ M K n m d} {u v : Site L}

variable {W : Weighted (Spatial.Survey R K n m)}

variable (A : Viewer P W j t) (B : Viewer Q W j t)
  {z : Spatial.Survey R K n m} {l₀ : SampleAt τ L K n m d R} {c e ε δ T : ℝ}

variable (hr : j+t^8000+5 ≤ R) (hx : l₀ ∈ A.pairs.dom)


theorem size_bill (hc : (Q.root n).eval (Q.stress (Q.answer n i)) ≤ c)
    (u : Site L) : A.pairs.eval (A.via B (Q.sizeBill n i) u) ≤ 2*c+1 :=
  (A.via_bound B (fun _ => mul_nonneg (abs_nonneg _) (Q.incline_nn _ _))).trans
    (Q.mixed_mean _ hc _ _)

theorem height_bill (hc : (Q.root n).eval (Q.stress (Q.answer n i)) ≤ c) (hc₀ : 1 ≤ c)
    (hu : separation 0 u ≤ 16*2^k) (hk : 16*2^k ≤ R) :
    A.pairs.eval (A.via B (Q.originBill n i) u) ≤ 250*c*↑(2^k:ℕ) := by
  refine (A.via_bound B (f:=Q.originBill n i) fun _ => add_nonneg
    (mul_nonneg (abs_nonneg _) (Q.incline_nn _ _))
    (mul_nonneg (abs_nonneg _) (abs_nonneg _))).trans ?_
  let v := mirror A.hd B.hd u
  have hv : separation 0 v ≤ 16*2^k := (mirror_length _ _ (hu.trans hk)).trans_le hu
  have he := Q.weighted_shift (Q.answer n i) (J:=fun y => (Q.load (slid v y):ℝ))
    (show 0 ≤ 2*c+1 by linarith) (Q.mixed_mean _ hc v) hv
  unfold originBill
  rw [eval_add]
  refine (add_le_add (Q.mixed_mean _ hc v v) he).trans ?_
  rw [Nat.cast_mul,Nat.cast_ofNat]
  have hp : (1:ℝ) ≤ ↑(2^k:ℕ) := Nat.one_le_cast.mpr (one_le_pow₀ (by decide))
  nlinarith only [hp,hc₀]

include hr in
theorem spread_cost (hu : separation 0 u ≤ j)
    (hc : (P.root n).eval (P.stress (P.answer n i)) ≤ c)
    (hc' : (Q.root n).eval (Q.stress (Q.answer n i)) ≤ c) (hc₀ : 1 ≤ c) :
    A.pairs.eval (fun z => (A.diffView B i z).spread u) ≤ 8*c := by
  refine (eval_mono _ fun _ hz => A.size B hr hz hu i).trans ?_
  rw [eval_add]
  exact (add_le_add (A.size_bill A hc u) (A.size_bill B hc' u)).trans (by linarith only [hc₀])

include hr in
theorem height_cost (hu : separation 0 u ≤ 16*2^k) (hk : 16*2^k ≤ j)
    (hc : (P.root n).eval (P.stress (P.answer n i)) ≤ c)
    (hc' : (Q.root n).eval (Q.stress (Q.answer n i)) ≤ c) (hc₀ : 1 ≤ c) :
    A.pairs.eval (fun z => (A.diffView B i z).height u) ≤ 500*c*↑(2^k:ℕ) := by
  have hR := hk.trans (show j ≤ R by omega)
  refine (eval_mono _ fun _ hz => A.height B hr hz (hu.trans hk) i).trans ?_
  rw [eval_add]
  exact (add_le_add (A.height_bill A hc hc₀ hu hR)
    (A.height_bill B hc' hc₀ hu hR)).trans_eq (by ring)

end Mott.Scene.Trial.Viewer
