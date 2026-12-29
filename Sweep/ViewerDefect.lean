module

public import Sweep.ViewerSpread

/-! # The common current cancels after conditioning and the discount errors add -/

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


include hr hx in
theorem one_debt (hu : separation 0 u + 2 ≤ j) (i : Axis) :
    (B.samples l₀.1).eval (fun y => P.slotSum l₀.2 (fun z =>
      |balanceAt (P.network l₀.2.2) (P.bring Q A.hd B.hd j t l₀.2 i y) z -
        P.drive l₀.2.2 i z|) u) =
    A.via B (fun v y => Q.unpaid i (slid v y)) u l₀ :=
  eval_congr _ fun _ hy => (A.comparable B hr hx hy).residue hu i

include hr hx in
theorem debt (hu : separation 0 u + 2 ≤ j) (i : Axis) :
    (A.diffView B i l₀).defect u ≤
      A.via A (fun v y => P.unpaid i (slid v y)) u l₀ +
      A.via B (fun v y => Q.unpaid i (slid v y)) u l₀ :=
  (column_error (A.unit_mass (A.includes hx).1) (B.unit_mass (A.includes hx).1)
    (P.network l₀.2.2) (P.site l₀.2.2) (P.drive l₀.2.2 i) (l₀.2.1+u)
    (P.bring P A.hd A.hd j t l₀.2 i) (P.bring Q A.hd B.hd j t l₀.2 i)).trans_eq
      (congrArg₂ (· + ·) (A.one_debt A hr hx hu i) (A.one_debt B hr hx hu i))

theorem one_debt_cost
    (hc : (Q.root n).eval (Q.stress (Q.answer n i)) ≤ c)
    (hw : Q.work i (Q.answer n i) ≤ e) (u : Site L) :
    A.pairs.eval (A.via B (fun v y => Q.unpaid i (slid v y)) u) ≤ (e+c)/M := by
  refine (A.via_bound B (fun _ => Q.unpaid_nn _ _)).trans ?_
  rw [Q.slide_eval]
  exact Q.unpaid_cost hc hw

include hr in
theorem debt_cost (hu : separation 0 u + 2 ≤ j)
    (hc : (P.root n).eval (P.stress (P.answer n i)) ≤ c) (hw : P.work i (P.answer n i) ≤ e)
    (hc' : (Q.root n).eval (Q.stress (Q.answer n i)) ≤ c) (hw' : Q.work i (Q.answer n i) ≤ e) :
    A.pairs.eval (fun z => (A.diffView B i z).defect u) ≤ (e+c)/L + (e+c)/M := by
  refine (eval_mono _ fun _ hz => A.debt B hr hz hu i).trans ?_
  rw [eval_add]
  exact add_le_add (A.one_debt_cost A hc hw u) (A.one_debt_cost B hc' hw' u)

end Mott.Scene.Trial.Viewer
