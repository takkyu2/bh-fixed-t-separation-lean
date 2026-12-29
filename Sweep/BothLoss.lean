module

public import Sweep.LostDiagonal

/-! # Joint sampling on the first and last interior rows -/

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
theorem both_losses [NeZero t] (hw : DeepTile M ℓ t)
    (hs : ∀ X, ℓ.useful A X → F.OpenSound ℓ.B X)
    (hr : RootRead ℓ A F z c a₀ q₀) (i₀ : Fin (M+1)) (X : Point) :
    (unif (Site t)).eval (fun v => flag (¬filled F ℓ A i₀ z c (midpoint H v) X)) ≤
      ((ℓ.B:ℝ)+1) * (512*(boxLaw L H X).eval (fun x => flag (¬claimed a₀ q₀ x))) := by
  let f := fun x => flag (¬claimed a₀ q₀ x)
  have hf : 0 ≤ (boxLaw L H X).eval f := Weighted.eval_nonneg _ fun _ _ => flag_nonneg _
  let E (e : Bool × Fin (ℓ.B+1)) (v : Site t) :=
    ¬(F.machine.run c).SameCycle z (F.mark (endRow i₀ e.1) (pointOn H X e.2.val v))
  by_cases hu : ℓ.useful A X
  swap
  · refine (Weighted.eval_upper _ (unif_total _) (a := 0) ?_).trans
      (mul_nonneg (by positivity) (mul_nonneg (by norm_num) hf))
    intro v _
    exact (flag_zero (not_not.mpr (fun he => (hu he).elim))).le
  rw [← Weighted.event_flag]
  have hh (v : Site t) (_ : v ∈ (unif (Site t)).dom)
      (hv : ¬filled F ℓ A i₀ z c (midpoint H v) X) : ∃ e ∈ univ, E e v := by
    have he : missing F ℓ.B i₀ z (midpoint H v) X c := by_contra fun h' => hv (fun _ => h')
    unfold missing at he
    push Not at he
    obtain ⟨b,y,hy,hb⟩ := he
    obtain ⟨d,_,rfl⟩ := mem_image.mp hy
    exact ⟨(b,d),mem_univ _,hb⟩
  refine ((unif _).event_union univ E hh).trans ?_
  refine (sum_le_sum (fun e _ => lost_diagonal hw (hs X hu) hu hr (endRow i₀ e.1) e.2)).trans ?_
  rw [sum_const,card_univ,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
  change 2*((ℓ.B:ℝ)+1) * (64 * (boxLaw L H X).eval f) ≤ _
  linarith only [mul_nonneg (by positivity : 0 ≤ (ℓ.B:ℝ)+1) hf]

end Mott.Wind
