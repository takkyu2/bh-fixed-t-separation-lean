module

public import Sweep.MintSample

/-! # Domination of the arc energy with a weight depending on the retained set -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Scene
set_option synthInstance.maxSize 512


open Wind Wind.Resolvent Wind.Full Spatial
variable {τ : Type} {L K n m d : ℕ} [NeZero K] [NeZero L] [Fintype τ] {r w ρ : ℝ}
  {B : Book τ L K n m (L^3) d} {cal : Calendar τ m d}
  (hr : 0 ≤ r) (hw : 0 ≤ w) (hp : 0 < ρ) (hu : ρ ≤ 1/2)

variable (cal : Calendar τ m d) (hk : 2 ≤ K) (hl : 3 ≤ L) (hs : L^3 ≤ K)
  {s : ℝ} (U : MeshSize s r w m)

variable [DecidableEq τ]
open Spray Sweep.Chain

variable {q : ℝ} {V Q b l₀ κ : ℕ} (T : Timing s r q V Q b d l₀ w) (E : Weeks κ l₀ m)
open Weighted


theorem paid_board (B : Book τ L K n m (L^3) d) (π : Reel (L^3) n m)
    (i : Axis) (W : Finset (activeFilm B) → ℝ) (hW : ∀ A, 0 ≤ W A) :
    let S := uniformPins (↥(activeFilm B)) hp hu
    let D := smallCircuit B π
    (blend B.Mark S).eval (fun c => W (kept D c) *
      arcPower (D.run c.1) (Spray.marks c.2) (B.floorStep i)) ≤
      (blend B.Mark S).eval (fun c => W (kept D c) *
        kernelEnergy D S (kept D c) (B.floorStep i)) := by
  let S := uniformPins (↥(activeFilm B)) hp hu
  let D := smallCircuit B π
  refine le_trans ?_ (all_second D S (covers_all _ _ _) W (fun _ => B.floorStep i)).symm.le
  refine eval_mono _ fun c _ => le_add_of_nonneg_right ?_
  exact mul_nonneg zero_le_two (sum_nonneg fun _ _ => mul_nonneg (hW _) (sq_nonneg _))

theorem paid_premium (i : Axis) (t : ℝ) :
    let μ := law hr hw hp hu cal hk hl hs n
    μ.eval (fun x => premium t x * arcScore i x) ≤
      μ.eval (fun x => premium t x * energy hp hu i x) := by
  let W : ∀ B : Book τ L K n m (L^3) d, Finset (activeFilm B) → ℝ :=
    fun B A => |flow (Bead.label (rowLabel B)) A - t|
  let f : BoardTest τ L K n m d := fun B π c => W B (kept (smallCircuit B π) c) *
    arcPower ((smallCircuit B π).run c.1) (Spray.marks c.2) (B.floorStep i)
  let F : BoardTest τ L K n m d := fun B π c => W B (kept (smallCircuit B π) c) *
    kernelEnergy (smallCircuit B π) (uniformPins _ hp hu) (kept (smallCircuit B π) c) (B.floorStep i)
  refine (sample_law hr hw hp hu cal hk hl hs f).trans_le
    (le_trans ?_ (sample_law hr hw hp hu cal hk hl hs F).symm.le)
  refine eval_mono _ fun z _ => ?_
  split
  · exact eval_mono _ fun π _ => paid_board hp hu _ _ _ _ (fun A => abs_nonneg _)
  exact le_rfl

def amount (e : ℕ) := (e:ℝ)*2^e

theorem amount_nn (e : ℕ) : 0 ≤ amount e := by unfold amount; positivity

theorem gain_error {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) (i : Axis) (e : ℕ) (a : Scene τ L K n m d) :
    |gain i e a - (t^e*Lace.excess e) * arcScore i a| ≤
      amount e * (premium t a * arcScore i a) := by
  obtain ⟨h₁,h₂⟩ := stake_unit a
  have h : |stake a^e - t^e| ≤ amount e * premium t a := by
    rcases le_total t (stake a) with he|he
    · rw [abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ ht.1 he _)),
        premium,abs_of_nonneg (sub_nonneg.mpr he)]
      exact Lace.powers ht.1 he (h₂.trans one_le_two) e
    rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ h₁ he _)),
      premium,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr he)]
    exact Lace.powers h₁ he (ht.2.trans one_le_two) e
  obtain ⟨h₃,h₄⟩ := Lace.excess_unit e
  have ha := arcScore_nn i a
  rw [gain,mul_assoc (t^e),← sub_mul,abs_mul,abs_of_nonneg (mul_nonneg h₃ ha),← mul_assoc (amount e)]
  exact mul_le_mul h (mul_le_of_le_one_left ha h₄) (mul_nonneg h₃ ha)
    (mul_nonneg (amount_nn e) (abs_nonneg _))

end Mott.Scene
