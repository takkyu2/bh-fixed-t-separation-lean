module

public import Sweep.TileBound

/-! # Removing exceptional routings at a bounded fourth-weighted cost -/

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

set_option exponentiation.threshold 2500000
variable {B : Book τ L K n m (L^3) d} {π : Reel (L^3) n m}
open Spray Wind.Scale



def regular (x : Scene τ L K n m d) :=
  x.book.preparedFor P.A.Q P.A.m P.A.r ∧
  closeGrid (circuit x) x.book.floorSite P.A.Q P.A.m (active x) ∧
  ¬ outlier (circuit x) (P.A.r/4096) x.book.floorSite P.A.Q P.A.m (coins x) (active x)

def loss : Test τ L K n m d := fun B π y =>
  flag (¬ (B.preparedFor P.A.Q P.A.m P.A.r ∧
    closeGrid (smallCircuit B π) B.floorSite P.A.Q P.A.m (kept (smallCircuit B π) y) ∧
    ¬ outlier (smallCircuit B π) (P.A.r/4096) B.floorSite P.A.Q P.A.m y.1
      (kept (smallCircuit B π) y))) * (#(activeFilm B):ℝ)^4

theorem loss_le (hπ : B.Aligned π) (h : B.preparedFor P.A.Q P.A.m P.A.r) :
    (P.draw B).eval (P.loss B π) ≤ 1 := by
  obtain ⟨hq,η,F,he,hp,hr⟩ := (show B.preparedFor P.A.Q P.A.m P.A.r from h)
  have ht := (hr π hπ).2
  rw [pow_zero] at ht
  let S := uniformPins (↥(activeFilm B)) P.hi.fits.small P.hi.fits.upper
  have hu := tile_rate (smallCircuit B π) S (fun _ => rfl) he hp P.hi.fits.upper
    B.floorSite P.A.Q P.A.m F
  unfold loss
  simp only [h,true_and,not_and_or,not_not,mul_comm (flag _)]
  rw [Weighted.eval_mul,← Weighted.event_flag]
  refine (mul_le_mul_of_nonneg_left hu (by positivity)).trans ?_
  refine le_trans (mul_le_mul_of_nonneg_right ?_
    ((openingRisk_nn _ _ _ _ _ _).trans (opening_tile _ _ _ _ _ _))) ht
  have hN := crowded_card hq univ
  rw [card_univ,Fintype.card_coe] at hN
  have hl : (1:ℝ) ≤ L := by exact_mod_cast (NeZero.pos L : 1 ≤ L)
  have hc := P.hi.boxes.trans (show P.A.t ≤ L by simpa only [pow_one] using P.hi.room_for (i:=1) (by decide))
  have h₁ : (#(activeFilm B):ℝ) ≤ (L:ℝ)^12 := by
    refine hN.trans ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (by positivity)).trans ?_)
    rw [← pow_succ']
    exact pow_le_pow_right₀ hl (by decide)
  exact (pow_le_pow_left₀ (by positivity) h₁ 4).trans (pow_le_pow_right₀ (one_le_pow₀ hl) (by decide))

theorem loss_paid (hpaid : P.paid n) :
    (P.law n).eval (fun x => flag (¬P.regular x) * (#(activeFilm x.book):ℝ)^4) ≤ 2 := by
  rw [show (2:ℝ) = 1 + 1 by norm_num]
  refine P.budget hpaid P.loss zero_le_one zero_le_one (fun _ _ hπ => P.loss_le hπ) ?_
  intro B π _ y
  unfold loss flag
  split <;> simp

end Mott.Scene.Trial
