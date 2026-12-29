module

public import Sweep.ViewerCharge

/-! # Paying for search distance and fiber multiplicity in the chosen template -/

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


include hx in
theorem load (i : Axis) (u : Site L) :
    (A.diffView B i l₀).difficulty (A.sizes l₀) u ≤
      2*P.stress (P.answer n i) (slid u l₀.2) := by
  rw [Canvas.difficulty,Nat.cast_add,two_mul]
  exact add_le_add (P.radius_small (P.answer n i) (slid u l₀.2))
    ((Nat.cast_le.mpr (P.recover_count (A.includes hx).2.1.1 (l₀.2.1+u))).trans
      (P.count_small _ (slid u l₀.2)))

theorem load_mean (hc : (P.root n).eval (P.stress (P.answer n i)) ≤ c) (u : Site L) :
    A.pairs.eval (fun z => (A.diffView B i z).difficulty (A.sizes z) u) ≤ 8*c := by
  have he := (eval_nonneg _ (fun x _ => P.stress_nn (P.answer n i) x)).trans hc
  refine (eval_mono _ fun _ hz => A.load B hz i u).trans ?_
  rw [eval_mul]
  have hh := A.second (f:=fun y => P.stress (P.answer n i) (slid u y))
    (fun _ => P.stress_nn _ _)
  rw [P.slide_eval] at hh
  linarith only [hh,hc,he]

end Mott.Scene.Trial.Viewer
