module

public import Sweep.BandFilm

/-! # A size bound on the low modes without geometric assumptions -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Spatial
set_option synthInstance.maxSize 512

open Wind Wind.Resolvent Sweep.Chain Patch Tags
open Wind.Scale Spray
variable {L a j : ℕ} [NeZero L] {η r R : ℝ}
  {X ι : Type} [Fintype X] [Fintype ι] [DecidableEq ι]
  {s : X → Site L} {g : Axis → X → ℝ} {D : Switches ι X}
namespace Bands
variable {A : Bands} {F : ℕ} {Y : Type}
open Book
variable {τ : Type} [Fintype τ] [DecidableEq τ] {K n m p d : ℕ} [NeZero K]
  {cal : Calendar τ m d} (h : A.Fits L) {b : LocalTerm} {i : Axis} {o : Site L}

variable [NeZero p] (B : Book τ L K n m p d) {π : Reel p n m}
variable {u : Cutoffs}


theorem flow_bound {q : X → ℝ} (hs : ∀ x, |q x| ≤ 1) (T : Finset X) :
    flow q T ^ 2 ≤ (Fintype.card X:ℝ)^4 := by
  have he : |flow q T| ≤ Fintype.card X := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun x _ => hs x)).trans ?_)
    rw [sum_const,nsmul_eq_mul,mul_one]
    exact Nat.cast_le.mpr (card_le_univ _)
  rw [← sq_abs]
  refine (pow_le_pow_left₀ (abs_nonneg _) he 2).trans ?_
  have hu : (Fintype.card X:ℝ) ≤ (Fintype.card X:ℝ)^2 := by
    exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) (Fintype.card X)
  rw [show 4 = 2*2 from rfl,pow_mul]
  exact pow_le_pow_left₀ (by positivity) hu _

theorem film_rough : film h B ≤ 48018 * (#(activeFilm B):ℝ)^4 := by
  rw [film,← Weighted.positive_eval]
  refine Weighted.eval_upper _ (by rw [Weighted.positive_total,spool_total]) fun π hπ => ?_
  have ha := B.aligned (B.chart.follows_of_ne (mem_filter.mp hπ).2)
  have hf := B.floor_embedded ha.follows
  refine Weighted.eval_upper _ (total_blend _ _) fun z _ => ?_
  unfold partialMass tested
  refine le_trans (scan_mono ?_) (scan_const L A.R (by positivity))
  intro i k e
  rw [← Fintype.card_coe]
  exact flow_bound (modeR_size B.floorSite (fun x => (hf.2 i z.1 x).1) k e) _

end Bands

end Mott.Spatial
