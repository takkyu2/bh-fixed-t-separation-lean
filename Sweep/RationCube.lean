module

public import Sweep.RationJoint

/-! # A fixed-range formula for the local contribution to the work -/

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

set_option exponentiation.threshold 250000000000

variable {d₀ b j C : ℕ} [NeZero b] {i : Axis}
variable {t p D : ℕ}

open Patch
variable {k R : ℕ}


variable {e l : ℕ} {u v : Site L}

variable {x : Scene τ L K n m d}

variable {hd : width R ≤ L} {q : ℕ} {B : ℝ} {f : Spatial.Survey R K n m → ℝ}

open Spatial.Bands

open Weighted
variable {W : Weighted (Spatial.Survey R K n m)} {G : Root τ L K n m d → Prop}
  {hd₁ : width k ≤ L} {hd₂ : width D ≤ L} {F : Root τ L K n m d → ℝ}
  {δ ε : ℝ}

variable {c z : ℝ} (U : P.Potential n)


abbrev Trio (b : ℕ) := Site b × Site b × Site b

def hop (L : ℕ) [NeZero L] (x : Trio b) :=
  Spatial.offset L x.1 + (Spatial.offset L x.2.1 + Spatial.offset L x.2.2)

omit [NeZero b] in
theorem hop_span (hb : b ≤ L) (x : Trio b) : separation 0 (hop L x) ≤ 9*b := by
  have he (y : Site b) : separation (0:Site L) (Spatial.offset L y) ≤ 3*b := by
    simpa only [zero_add] using offset_length hb (0:Site L) y
  exact (extend_distance _ _).trans ((Nat.add_le_add (he x.1)
    ((extend_distance _ _).trans (Nat.add_le_add (he x.2.1) (he x.2.2)))).trans (by omega))

omit [NeZero b] in
theorem hop_move (hb : b ≤ L) (x : Trio b) (u : Site L) : separation (u+hop L x) u ≤ 9*b := by
  rw [sep_symm]
  simpa only [add_zero] using (distance_plus 0 (hop L x) u).trans_le (hop_span hb x)

omit [DecidableEq τ] in
theorem broad_hop (F : Root τ L K n m d → ℝ) (x : Root τ L K n m d) (b : ℕ) :
    broad b F x = (unif (Trio b)).eval fun y => F (slid (hop L y) x) := by
  simp only [broad,block,Spatial.smooth,Trio,unif_prod,slid,hop,add_assoc]

def taskAt (i : Axis) (b : ℕ) (u : Site L) (y : Root τ L K n m d) :=
  (unif (Trio b)).eval fun z => P.anchored U i (u+hop L z) u y

theorem task_eval (i : Axis) (u : Site L) :
    (P.root n).eval (P.taskAt U i b u) =
    P.work i U - P.pair (broad b (P.current i)) (P.baseValue U) := by
  unfold taskAt
  rw [eval_swap]
  simp only [P.anchor_eval,add_sub_cancel_left,eval_sub,const_eval _ (unif_total _)]
  congr 1
  unfold pair
  rw [eval_swap]
  exact eval_congr _ fun y _ => by rw [eval_right,broad_hop]

theorem task_loses (hf : (P.root n).eval (P.stress U) ≤ c) (hz : 0 < z)
    (i : Axis) (hb : b ≤ L) (u : Site L) (ε : ℝ) :
    (P.root n).loses (P.taskAt U i b u) ε ((1+2*((9*b:ℕ):ℝ))*deleteRate c z ε) :=
  loses.average _ (unif_total (Trio b)) fun y _ _ ha he =>
    P.deleted_anchor U hf ha he hz i (hop_move hb y u)

end Mott.Scene.Trial
