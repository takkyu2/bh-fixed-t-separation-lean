module

public import Sweep.TileResult

/-! # Using the film budget for arbitrary observables of the compressed network -/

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

abbrev Test (τ : Type) (L K n m d : ℕ) [NeZero K] [NeZero L] [Fintype τ] :=
  BoardTest τ L K n m d

def draw (B : Book τ L K n m (L^3) d) :=
  blend B.Mark (uniformPins (↥(activeFilm B)) P.hi.fits.small P.hi.fits.upper)


theorem draw_total (B : Book τ L K n m (L^3) d) : (P.draw B).total = 1 :=
  Bands.total_blend _ _

theorem sample_upper (f : Test τ L K n m d) (b : Book τ L K n m (L^3) d → ℝ)
    (h : ∀ B π, B.Aligned π → (P.draw B).eval (f B π) ≤ b B) :
    (P.law n).eval (sample f) ≤ (P.law n).eval (fun x => b x.book) := by
  rw [law,sample_law,law_eval]
  refine Weighted.eval_mono _ fun z hz => ?_
  have h₀ : canonW (L^3) (cubicRates L r) 0 (w/((n+1:ℕ):ℝ)) z ≠ 0 := (mem_filter.mp hz).2
  rw [dite_eq_left h₀,dite_eq_left h₀,drawn_eval]
  simp only [Weighted.eval_const,pin_total,unif_total,mul_one]
  let B := registerFilm cal P.two P.side P.capacity h₀
  rw [onFilm,← Weighted.positive_eval]
  refine Weighted.eval_upper _ (by rw [Weighted.positive_total,spool_total]) fun π hπ => ?_
  exact h B _ (B.aligned (B.chart.follows_of_ne (mem_filter.mp hπ).2))

theorem budget (hpaid : P.paid n) (f : Test τ L K n m d) {b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : ∀ B π, B.Aligned π → B.preparedFor P.A.Q P.A.m P.A.r → (P.draw B).eval (f B π) ≤ b)
    (hu : ∀ B π, B.Aligned π → ∀ z, f B π z ≤ c*(#(activeFilm B):ℝ)^4) :
    (P.law n).eval (sample f) ≤ b+c := by
  refine (P.sample_upper f (fun B => b+c*B.breakdown P.A.Q P.A.m P.A.r) ?_).trans ?_
  · intro B π hπ
    unfold Book.breakdown
    split
    · rename_i he
      rw [mul_zero,add_zero]
      exact h _ _ hπ he
    exact ((P.draw B).eval_upper (P.draw_total B) (fun z _ => hu B π hπ z)).trans
      (le_add_of_nonneg_left hb)
  rw [Weighted.eval_add,Weighted.eval_mul,Weighted.const_eval _ (P.total n)]
  exact add_le_add le_rfl (mul_le_of_le_one_right hc hpaid)

end Mott.Scene.Trial
