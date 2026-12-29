module

public import Sweep.AnchorLift

/-! # A volume bound on lost cluster points in a useful tile -/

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

def RootRead (ℓ : Layout H) (A : Point → Prop) (F : Atlas ι p N M H)
    (z : Port p N M) (c : Toss ι) (a : Fin p₀) (q : Tip (Site L) p₀) :=
  ∀ X, ℓ.useful A X → ∀ x ∈ tiles H X, claimed a q (wrap L x) →
      (F.machine.run c).SameCycle z (F.mark 0 x)

omit [Fintype ι] in
theorem lost_diagonal [NeZero t] (hw : DeepTile M ℓ t)
    (hs : F.OpenSound ℓ.B X)
    (hu : ℓ.useful A X) (hr : RootRead ℓ A F z c a₀ q₀)
    (i : Fin (M+1)) (d : Fin (ℓ.B+1)) :
    (unif (Site t)).event (fun v =>
      ¬ (F.machine.run c).SameCycle z (F.mark i (pointOn H X d.val v))) ≤
      64*(boxLaw L H X).eval (fun x => flag (¬claimed a₀ q₀ x)) := by
  have ht := NeZero.pos t
  have hH := ℓ.width
  have hB := ℓ.speed
  have hh := hw.1
  have he (v : Site t) := pointOn_deep hw v X d
  choose g hg hm using fun v : Site t => interior_back hs (by omega) (he v) i c
  have hi : Function.Injective g := by
    intro v w hv
    have ha := back_injective (F.machine.run c) (i.val*(N+1))
      ((hm v).trans ((congrArg (F.mark 0) hv).trans (hm w).symm))
    exact pointOn_inj H X d ((hs.label (he v).mem i).1.symm.trans
      ((congrArg F.loc ha).trans (hs.label (he w).mem i).1))
  let f := fun y : Point => flag (¬claimed a₀ q₀ (wrap L y))
  rw [Weighted.event_flag,unif_eval,site_card,Nat.cast_pow,boxLaw_eval]
  have hle : (∑ v : Site t, flag (¬(F.machine.run c).SameCycle z (F.mark i (pointOn H X d.val v)))) ≤
      ∑ y ∈ tiles H X, f y := by
    refine le_trans (b := ∑ v, f (g v)) (sum_le_sum fun v _ => ?_) ?_
    · by_cases hv : claimed a₀ q₀ (wrap L (g v))
      · rw [flag_zero (not_not.mpr ((same_interior c (hm v)).mp (hr X hu _ (hg v) hv)))]
        exact flag_nonneg _
      rw [show f (g v) = 1 from flag_one hv]
      exact (flag_unit _).2
    rw [← sum_image hi.injOn]
    exact sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr (fun v _ => hg v))
      (fun _ _ _ => flag_nonneg _)
  refine (div_le_div_of_nonneg_right hle (by positivity)).trans ?_
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  have hh : (H:ℝ)^3 ≤ 64*(t:ℝ)^3 := by
    have hn := pow_le_pow_left₀ (Nat.cast_nonneg H)
      (by exact_mod_cast hw.2.1 : (H:ℝ) ≤ 4*t) 3
    rwa [mul_pow,show (4:ℝ)^3 = 64 by norm_num] at hn
  rw [mul_assoc,mul_left_comm]
  exact mul_le_mul_of_nonneg_left hh (sum_nonneg fun _ _ => flag_nonneg _)

end Mott.Wind
