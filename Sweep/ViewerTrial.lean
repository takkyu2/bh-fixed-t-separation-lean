module

public import Sweep.ViewerLoad

/-! # Using the simultaneous estimates of the canonical trial construction -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Scene.Trial
set_option synthInstance.maxSize 512


open Wind Wind.Resolvent Wind.Full Spatial Sweep.Chain Sweep.FilmEnergy
variable {τ : Type} {L M K n m d a : ℕ} [NeZero K] [NeZero L] [NeZero M]
  [Fintype τ] [DecidableEq τ] {s r w : ℝ} {cal : Calendar τ m d}


open Patch Weighted
set_option exponentiation.threshold 250000000000
variable {P : Trial cal s r w a L K} {Q : Trial cal s r w a M K}
  {R j k t b l : ℕ} {i : Axis} {hl : width R ≤ L} {hm : width R ≤ M}
  {x : Root τ L K n m d} {y : Root τ M K n m d} {u v : Site L}

variable {p C J : ℕ} {v₀ g : ℝ}


def audited (P : Trial cal s r w a L K) (p C J : ℕ) (v₀ g : ℝ) (n : ℕ) (i : Axis) :=
  Season a p C m w J ∧ P.paid n ∧ P.spectrum p n ∧ P.family C p n ∧ P.reports v₀ g n i

namespace audited
variable (h : P.audited p C J v₀ g n i)
include h

theorem cost : P.work i (P.answer n i) ≤ workLimit J :=
  P.work_limit h.1 h.2.1 h.2.2.1 h.2.2.2.1 (P.reports_small h.2.2.2.2)

theorem stress : (P.root n).eval (P.stress (P.answer n i)) ≤ stressLimit J :=
  P.stress_bound h.1 h.2.1 h.2.2.1 h.2.2.2.1 (P.reports_small h.2.2.2.2)

theorem along (hl : 2^l ≤ L) (d' : Axis) (o u : Site L) :
    (P.root n).eval (fun y => |P.currentAt d' l (slid o y)| * P.tiltAt n i (slid u y)) ≤
      scaleFee J l (stressLimit J) :=
  P.current_incline _ (stressLimit_one J) h.stress h.1 h.2.1 h.2.2.1 h.2.2.2.1 hl d' o u

theorem movement (hl : 2^l ≤ L) (d' : Axis) (o u v : Site L) :
    (P.root n).eval (fun y => |P.currentAt d' l (slid o y)| *
      |P.rise n i u y - P.rise n i v y|) ≤ separation u v * (2*scaleFee J l (stressLimit J)) :=
  P.weighted_change (P.answer n i) (J:=fun x => P.currentAt d' l (slid o x))
    (scaleFee_nn _ _ (zero_le_one.trans (stressLimit_one _))) (h.along hl d' o) le_rfl

theorem wind (hl : 2^l ≤ L) (u : Site L) :
    |Sweep.I v₀ g i L / L - (P.root n).eval (P.revenue n i (2^l) u)| ≤
      fineRate J L + broadRate J l :=
  P.winding_local h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2 hl u

end audited

end Mott.Scene.Trial
