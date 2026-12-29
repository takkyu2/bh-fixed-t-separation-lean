module

public import Sweep.BandLaw
public import Sweep.BondBill

/-! # The ordinary current contributes only the inverse band scale -/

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
open Sweep.Current Sweep.Bose Full
variable {u : Cutoffs} {K n m : ℕ} {v g : ℝ}


theorem fixed_eval (W : Weighted Y) (hw : W.total = 1)
    (A : Bands) (u : Cutoffs) (L : ℕ) (f g : Y → ℝ) :
    W.eval (fun y => A.fixedCost u L (f y) (g y)) = A.fixedCost u L (W.eval f) (W.eval g) := by
  simp only [fixedCost,packetPrice,baseBudget,Weighted.eval_mul,Weighted.eval_add,
    Weighted.eval_right,W.const_eval hw]

theorem fixed_mono (hR : 0 < A.R) (u : Cutoffs) (L : ℕ)
    {x x' y y' : ℝ} (hx : x ≤ x') (hy : y ≤ y') :
    A.fixedCost u L x y ≤ A.fixedCost u L x' y' := by
  have : 0 ≤ A.rate u := packetRate_pos _ _ _ hR
  unfold fixedCost packetPrice baseBudget
  gcongr

theorem scan_low (hR : 0 < R) (hl : R ≤ L) {x : ℝ} (hx : 0 ≤ x) :
    scan R (fun _ (_ : Site L) _ => x) ≤ 48018 * x / R := by
  simp only [scan,sum_const,card_univ,Fintype.card_bool,nsmul_eq_mul,← sum_mul,
    show Fintype.card Axis = 3 from Fintype.card_fin 3,Nat.cast_ofNat]
  have hv : 0 < ((L^3:ℕ):ℝ) := by have := NeZero.pos L; positivity
  calc
    _ ≤ 3 * (((L^3:ℕ):ℝ)⁻¹ * (8002 * ((L^3:ℕ):ℝ) / R * (2*x))) := by
      gcongr
      exact low_mass L hR hl
    _ = 48012 * x / R := by field_simp; ring
    _ ≤ _ := by gcongr; norm_num

omit [NeZero L] in
theorem bond_low (hL : 3 ≤ L) (hp : L^3 ≤ K) (m : ℕ)
    (hv : 0 < v) (hg : 0 < g) (hR : 0 < R) (hl : R ≤ L) :
    ∀ᶠ n in atTop, (bondLaw L K n m (inv_nonneg.mpr hg.le) (stepTime m hv hg)).eval
      (bondLow hp R) ≤ 48018 * (3 * v * (L:ℝ)^3) / R := by
  have : NeZero L := ⟨by omega⟩
  have hf (k : Site L) (e : Bool) (x : Site L) : |modeTest k e x| ≤ 1 := by
    rw [← norm_wave x k]
    cases e
    · exact Complex.abs_im_le_norm _
    exact Complex.abs_re_le_norm _
  have hh : ∀ᶠ n in atTop, ∀ i k e,
      meshSignal hp n m (inv_nonneg.mpr hg.le) (stepTime m hv hg) i (modeTest k e) ≤
        3 * v * (L:ℝ)^3 :=
    eventually_all.mpr fun i => eventually_all.mpr fun k => eventually_all.mpr fun e =>
      signal_estimate hL hp m hv hg i _ (hf k e)
  filter_upwards [hh] with n hn
  unfold bondLow
  rw [scan_eval]
  exact le_trans (scan_mono (H := fun _ _ _ => 3 * v * (L:ℝ)^3) hn)
    (scan_low hR hl (by positivity))

end Bands

end Mott.Spatial
