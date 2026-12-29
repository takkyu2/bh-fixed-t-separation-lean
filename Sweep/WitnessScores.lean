module

public import Sweep.WitnessThin

/-! # Averaging the refinement estimate against an independent pin process -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Wind.Resolvent
set_option synthInstance.maxSize 512

variable {α : Type} [Fintype α] {f g : Perm α} {x y z a b : α}
  {B P C : Finset α} {q d : α → ℝ}

variable {ι : Type} [Fintype ι] [DecidableEq ι] (D : Switches ι α)
  {i : ι} {c : Toss ι}


variable {d : Toss ι} {U : Finset α}

open Sweep.Chain
variable {L Q m : ℕ} [NeZero L] {s : α → Site L} {u : α → ℝ}

open Sweep.Current Sweep.Bose
variable {q₃ : Axis → α → ℝ} {R δ : ℝ} {j : Axis}

variable {ρ : ℝ} {F : ℕ}

variable {κ : ℝ}

open Spray
variable (S : Spray α) {J N t k n : ℕ} {r η : ℝ}

open TestSet



variable {Ω : Type} (W : Weighted Ω) (e : Ω → Perm α) (v : Ω → α → ℝ)


def scorePieces :=
  W.eval fun a => draw S univ (pieces (e a) (v a))

def scoreFar (s : α → Site L) (t : ℕ) :=
  W.eval fun a => S.law.eval fun y => farPower (e a) (marks y) s t (v a)

def scoreFull (s : α → Site L) (t : ℕ) :=
  W.eval fun a => farPower (e a) univ s t (v a)

theorem score_nn : 0 ≤ scorePieces S W e v :=
  Weighted.eval_nonneg _ fun _ _ => Weighted.eval_nonneg _ fun _ _ => pieces_pos _ _ _

omit [NeZero L] in
theorem score_top (hW : W.total = 1) (hw : ∀ a, wide (e a) s t (v a))
    (hq : ∀ a x, |v a x| ≤ 1) (hr : ∀ z, S.p z = r) (hp : 1/4 ≤ r) (hu : r ≤ 1/2)
    (hJ : 1 ≤ J) (k : ℕ) :
    scorePieces S W e v ≤ (2*markLoss J k)*scoreFull W e v s t + thinError α k := by
  have hJ' : (1:ℝ) ≤ J := by exact_mod_cast hJ
  have hv := markLoss_ge hJ' k
  have hh : (1:ℝ)/J ≤ 1 := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1) hJ' |>.trans_eq (by norm_num)
  have hc : (thinError α k) = W.eval (fun _ => thinError α k) := by
    rw [Weighted.eval_const,hW,mul_one]
  rw [hc,scoreFull,← Weighted.eval_mul,← Weighted.eval_add]
  refine Weighted.eval_mono _ fun a _ => (pieces_thin S (hw a) (hq a) hr hp hu hJ' _ k).trans ?_
  rw [pieces_full (hw a),← add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right (by linarith) (far_nn _ _ _ _ _)) le_rfl

omit [NeZero L] in
theorem score_twice (hW : W.total = 1) (hw : ∀ a, wide (e a) s t (v a))
    (hq : ∀ a x, |v a x| ≤ 1) (hr : ∀ z, S.p z = r) (hp : 0 < r) (hu : 2*r ≤ 1/2)
    (hJ : 1 ≤ J) (k : ℕ) :
    let H := uniformPins α (by linarith : 0 < 2*r) hu
    scorePieces S W e v ≤ (1+1/(J:ℝ))*scorePieces H W e v +
      markLoss J k*scoreFar H W e v s t + thinError α k := by
  intro H
  let R := uniformPins α (by norm_num : (0:ℝ) < 1/2) le_rfl
  have he (x : α) : S.p x = H.p x * R.p x := by
    rw [hr]; change r = 2*r * (1/2); ring
  have hc : (thinError α k) = W.eval (fun _ => thinError α k) := by
    rw [Weighted.eval_const,hW,mul_one]
  rw [hc,scoreFar,scorePieces,scorePieces,← Weighted.eval_mul,← Weighted.eval_mul,
    ← Weighted.eval_add,← Weighted.eval_add]
  refine Weighted.eval_mono _ fun a _ => ?_
  rw [draw_two S H R he,draw_full,draw_full,
    show thinError α k = H.law.eval (fun _ => thinError α k) by
      rw [Weighted.eval_const,total,mul_one],
    ← Weighted.eval_mul,← Weighted.eval_mul,← Weighted.eval_add,← Weighted.eval_add]
  exact Weighted.eval_mono _ fun y _ =>
    pieces_thin R (hw a) (hq a) (r := 1/2) (fun _ => rfl) (by norm_num) le_rfl
      (by exact_mod_cast hJ) _ k

end Mott.Wind.Resolvent
