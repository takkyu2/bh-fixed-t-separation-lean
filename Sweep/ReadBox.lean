module

public import Sweep.BothLoss

/-! # Reading the box under the transported label at the start of any strip -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott.Wind
set_option synthInstance.maxSize 512

open BoxGrid Chime
open scoped Fin.NatCast

variable {E : Type} {ι : Type} [DecidableEq ι] {p N M H B R W a d b K S : ℕ}
  {x y X Z : Point} {z v : Port p N M} {i : Fin (M+1)}
  {T E₀ P : Finset (Port p N M)} {c : Toss ι} {Y : Survey (Port p N M)}

open Atlas
variable {F : Atlas ι p N M H} {A : Point → Prop}
  {ℓ : Layout H} {G : ℕ → Point → Prop} {U : Finset Point}
  {C : ℕ} {ε q δ : ℝ}

variable {V : Finset Point} {f : Point → Point}
variable [Fintype ι]

variable {L g u Z₀ m k t : ℕ} {ζ η ρ : ℝ} {α : Fin p}
  {D₀ : Toss ι → Prop}



variable {i₀ : Fin (M+1)} {l j : ℕ} {Q : Toss ι → Point → ℝ}
  {centres : Site t → Point → Point}


variable {p₀ : ℕ} [NeZero L] [NeZero p₀] {a₀ : Fin p₀} {q₀ : Tip (Site L) p₀}

omit [Fintype ι] in
theorem lost_mean [NeZero t] (hw : DeepTile M ℓ t)
    (hs : ∀ X, ℓ.useful A X → F.OpenSound ℓ.B X)
    (hr : RootRead ℓ A F z c a₀ q₀) (i₀ : Fin (M+1))
    (hj : j ≤ l) (i : ℓ.Index l)
    (hi : 1-ζ ≤ (ℓ.area L l i).eval (touched {a₀} q₀)) (hη : (ℓ.B+1:ℝ)*(512*ζ) ≤ η) :
    (unif (Site (ℓ.b^j))).eval (fun u => (unif (Site t)).eval fun v =>
      gridAvg ℓ l j (i,u) (fun X => flag (¬filled F ℓ A i₀ z c (midpoint H v) X))) ≤ η := by
  let f (x : Site L) := flag (¬ claimed a₀ q₀ x)
  have he : (ℓ.area L l i).eval f ≤ ζ := by
    have hh : f = fun x => 1-touched {a₀} q₀ x := by
      funext x
      change flag (¬claimed a₀ q₀ x) = 1-flag (claimed a₀ q₀ x)
      by_cases hx : claimed a₀ q₀ x
      · rw [flag_zero (not_not.mpr hx),flag_one hx,sub_self]
      rw [flag_one hx,flag_zero hx,sub_zero]
    have : NeZero (ℓ.sideAt l) := ⟨(ℓ.side_pos l).ne'⟩
    rw [hh,Weighted.eval_sub,Weighted.const_eval _ (show (ℓ.area L l i).total = 1 from
      boxLaw_total _ _ _)]
    linarith
  refine le_trans (b := (unif (Site (ℓ.b^j))).eval (fun u => gridAvg ℓ l j (i,u)
    (fun X => ((ℓ.B:ℝ)+1) * (512 * (boxLaw L H X).eval f)))) ?_ ?_
  · apply Weighted.eval_mono
    intro u _
    unfold gridAvg
    rw [Weighted.eval_swap]
    exact Weighted.eval_mono _ fun v _ => both_losses hw hs hr i₀ (pickBox ℓ l j (i,u) v)
  · rw [grid_cover hj]
    simp only [Weighted.eval_mul,← boxLaw_mul L ℓ.width (pow_pos ℓ.base_pos l)]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he
      (by norm_num : (0:ℝ) ≤ 512)) (by positivity)).trans hη

omit [Fintype ι] in
theorem select_rows [NeZero t] (hw : DeepTile M ℓ t)
    (hs : ∀ X, ℓ.useful A X → F.OpenSound ℓ.B X)
    (hr : RootRead ℓ A F z c a₀ q₀) (i₀ : Fin (M+1))
    (hj : j ≤ l) (hη : (ℓ.B+1:ℝ)*(512*ζ) ≤ η) (hη' : 0 < η) :
    oneBox ζ (ℓ.area L l) a₀ q₀ ≤ 2*(unif (BoxDraw ℓ l j)).eval (fun w =>
      (unif (Site t)).event (fun v => samples F ℓ A i₀ z c l j η w (midpoint H v))) := by
  rw [oneBox,Weighted.event_flag,unif_prod,← Weighted.eval_mul]
  apply Weighted.eval_mono
  intro i _
  by_cases hi : 1-ζ ≤ (ℓ.area L l i).eval (touched {a₀} q₀)
  · rw [flag_one hi]
    let Q := unif (Site (ℓ.b^j) × Site t)
    have hm : Q.eval (fun s => gridAvg ℓ l j (i,s.1) (fun X => flag (¬filled F ℓ A i₀ z c (midpoint H s.2) X))) ≤ η := by
      rw [unif_prod]
      exact lost_mean hw hs hr i₀ hj i hi hη
    have hh := half_mean Q (unif_total _) _ (fun s => Weighted.eval_nonneg _
      (fun _ _ => flag_nonneg _)) hη' hm
    rw [Weighted.event_flag,unif_prod] at hh
    exact hh
  rw [flag_zero hi]
  exact mul_nonneg zero_le_two (Weighted.eval_nonneg _ fun _ _ => Weighted.event_nonneg _ _)

variable {Fs : ℕ → Atlas ι p N M H} {As : ℕ → Point → Prop}
  {rates loss : ℕ → ℝ} {copies : ℕ → ℕ}

theorem reach_cover (h : Climb ℓ g u Z₀ L)
    (d : RowChain Fs ℓ As j C S t m rates loss copies ζ i₀)
    (hw : 4*m ≤ 2^(8*u)) (ht : DeepTile M ℓ t)
    {a : Toss ι → Fin p₀} {Q : Toss ι → Tip (Site L) p₀}
    (hr : ∀ c, RootRead ℓ (As 0) (Fs 0) z c (a c) (Q c)) :
    (fair ι).law.eval (fun c => oneBox ζ (ℓ.area L (212*u)) (a c) (Q c)) ≤
      (fair ι).law.event (covering Fs ℓ As z j) +
        2*lacks ℓ (212*u) (fine u) (As 0) + ((j:ℝ)+2)/Z₀ := by
  have hq := d.quota 0 (Nat.zero_le _)
  have := hq.nonzero
  exact d.start h hw z (midpoint_valid ht)
    (fun _ => (Weighted.event_le _ _).trans_eq (unif_total _)) (fun c =>
      select_rows ht (d.season 0 (Nat.zero_le _)).forward.sound (hr c) i₀ (fine_sub u)
        hq.loss hq.rate)

end Mott.Wind

