module

public import Sweep.PinQuiet

/-! # Induction over fixed lengths for the local density in long cycles -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Tags
set_option synthInstance.maxSize 512

open Patch Catalogue
variable {R L k n m d K : ℕ} {r t h w β ε b : ℝ}
  {x y : Site L}

open Profile
variable {Ω : Type} {Y : Weighted Ω} {A : Weighted (Site L)} {z : ℝ}

theorem quiet_of_center (hy : Y.total = 1) (f : Ω → Site L → ℝ)
    (h : Y.eval (fun q => (A.eval (f q) - Y.eval (fun r => A.eval (f r)))^2) ≤ z) :
    quiet Y A f z := by
  simp only [sub_sq,Weighted.eval_add,Weighted.eval_sub,Weighted.eval_right,Weighted.eval_mul,
    Weighted.const_eval _ hy] at h
  unfold quiet
  linarith only [h]

theorem quiet_sub (hy : Y.total = 1) {f g u : Ω → Site L → ℝ}
    (hf : quiet Y A f (z/4)) (hg : quiet Y A g (z/4))
    (hu : ∀ q, A.eval (u q) = A.eval (f q) - A.eval (g q)) :
    quiet Y A u z := by
  let D := fun (p : Ω → Site L → ℝ) q => A.eval (p q) - Y.eval (fun r => A.eval (p r))
  apply quiet_of_center hy
  have hd (q : Ω) : D u q ^ 2 ≤ 2 * D f q ^ 2 + 2 * D g q ^ 2 := by
    have he : D u q = D f q - D g q := by
      simp only [D,hu,Weighted.eval_sub]
      ring
    rw [he]
    linarith only [sq_nonneg (D f q + D g q)]
  refine (Y.eval_mono fun q _ => hd q).trans ?_
  rw [Weighted.eval_add,Weighted.eval_mul,Weighted.eval_mul]
  unfold D
  linarith only [hf.centered hy,hg.centered hy]

def censusAt (a : ℕ) : LocalStat := fun _ q => q.census a

theorem subtract_length (a : ℕ) (q : Tip (Site L) (L^3)) (x : Site L) :
    censusAt (a+1) L q x = censusAt a L q x - chosen (a+1) L q x := by
  unfold censusAt Tip.census Marked.count chosen oneMark
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  unfold Long atSite flag
  split_ifs <;> first | norm_num1; done | exfalso; omega

theorem steady_census (m a : ℕ) (hr : 0 ≤ r) (ha : RateOK r w) (hw : 512 ≤ w) :
    steady m r w (censusAt a) := by
  induction a with
  | zero =>
    intro z hz
    obtain ⟨η,hη,hh⟩ := steady_stock m hr ha hw z hz
    refine ⟨η,hη,?_⟩
    filter_upwards [hh] with L hL
    intro n b P A hA hs
    have he (q : Tip (Site L) (L^3)) : A.eval (censusAt 0 L q) = A.eval (occupancy L q) :=
      (stock_zero q A).symm
    simp only [quiet,he]
    exact hL P A hA hs
  | succ a ih =>
    intro z hz
    obtain ⟨η,hη,hh⟩ := ih (z/4) (by positivity)
    obtain ⟨μ,hμ,hu⟩ := steady_chosen m a hr ha hw (z/4) (by positivity)
    refine ⟨min η μ,lt_min hη hμ,?_⟩
    filter_upwards [hh,hu] with L hL hL'
    intro n b P A hA hs
    refine quiet_sub P.total (hL P A hA (fun x => (hs x).trans (min_le_left _ _)))
      (hL' P A hA (fun x => (hs x).trans (min_le_right _ _))) ?_
    intro q
    rw [← Weighted.eval_sub]
    exact A.eval_congr fun x _ => subtract_length a q x

end Mott.Tags
