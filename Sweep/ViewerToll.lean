module

public import Sweep.ViewerNear

/-! # Uniform integrability permits exclusion of a small set at a single center -/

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

variable {p C J : ℕ} {v₀ g : ℝ}
  (hp : P.audited p C J v₀ g n i) (hq : Q.audited p C J v₀ g n i)

variable {q : ↥(P.bulk l₀.2.2)} {h : ℕ}


include hr hx in
theorem toll_local (hR : 3*j ≤ R) (hv : nearest (P.site l₀.2.2) (l₀.2.1+u) q)
    (he : separation 0 u + separation (l₀.2.1+u) (P.site l₀.2.2 q) ≤ j) (i : Axis) (l : ℕ) :
    |(A.diffView B i l₀).localLine i (2^l) u| *
      |(A.diffView B i l₀).V q - (A.diffView B i l₀).F u| ≤ A.toll B i l u l₀ := by
  rw [A.local_eq B hx,toll]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  change |(A.slotView A i l₀ q - A.slotView B i l₀ q) -
    (A.spaceView A i l₀ u - A.spaceView B i l₀ u)| ≤ _
  rw [sub_sub_sub_comm]
  exact (abs_sub _ _).trans (add_le_add (A.near A hr hx hR hv he i) (A.near B hr hx hR hv he i))

include hr hp hq in
theorem toll_mean (hu : separation 0 u + 9*2^l ≤ j) :
    A.pairs.eval (A.toll B i l u) ≤ 2*scaleFee J l (stressLimit J) := by
  have hl : 2^l ≤ R := by omega
  unfold toll
  simp only [mul_add,eval_add,two_mul]
  exact add_le_add (A.tier_incline A hr hp (A.fits hl) hu i)
    (A.tier_incline B hr hq (B.fits hl) hu i)

include hr hp hq in
theorem gap_mean (hR : 3*j ≤ R) (hu : separation 0 u + 9*2^l ≤ j)
    (hv : separation 0 u + h ≤ j) (hc : 0 < c) (hd : 0 ≤ δ)
    (he : A.pairs.event (fun z =>
      ¬(A.diffView B i z).clean (A.sizes z) u (2^l) h δ T) ≤ ε) :
    |A.pairs.eval (A.gapAt B i (2^l) u)| ≤ 2*losses (2^l) (stressLimit J) c ε +
      (h*travel (2^l) h δ + 2*scaleFee J l (stressLimit J)) := by
  have hl : 2^l ≤ R := by omega
  exact read_center A.bounded (A.fits hl) hd
    (fun z _ => A.sound B i z) (fun _ hz => A.routes B hz i) he
    (A.gap_loses B hp hq (A.fits hl) (B.fits hl) hc u ε)
    (fun _ hz => A.read_gap B hr hz hu i)
    (fun z _ => A.toll_nn B i l u z)
    (fun _ hz _ hq' hw => A.toll_local B hr hz hR hq' ((Nat.add_le_add_left hw _).trans hv) i l)
    (A.toll_mean B hr hp hq hu)

end Mott.Scene.Trial.Viewer
