module

public import Sweep.Conditioned

/-! # Removing neutral hard-core conditioning at fixed total charge -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Sweep.Neutral
set_option synthInstance.maxSize 512

open Mott Mott.Catalogue Sweep.Bits
variable {V Ω : Type} [DecidableEq V] [DecidableEq Ω] [Fintype Ω]
  (F : Catalogue V Ω) {Q : Ω → ℤ} {D : Finset V} {A B K T : Finset Ω} {w : Ω → ℝ}

theorem dominate (hw : ∀ z, 0 ≤ w z) (ht : ∀ z ∈ T, Q z = 0) (hd : Disjoint K T)
    (D : Finset V) {f : Finset Ω → ℝ} (hm : Monotone f) :
    locked F w Q D K T (fun J => avg fair J f) ≤
      F.massOn w D (fun A => flag (K ⊆ A) * flag (charge Q A = 0)) * avg (kept w) T f := by
  have he : F.massOn w D (fun A => flag (K ⊆ A) * flag (charge Q A = 0)) =
      locked F w Q D K T (fun _ => 1) := by simp only [locked,mul_one]
  rw [he,locked_sum F hw ht hd,locked_sum F hw ht hd,sum_mul,← retain]
  refine sum_le_sum fun B _ => ?_
  simp only [mul_one,mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (harris (odds_valid hw) (fun _ _ h => avg_mono_size fair_valid h hm) (decreasing F D B) _)
    (scale_pos hw _ _ _ _)

variable {Y : Type} [Fintype Y] [DecidableEq Y] {X : Ω → Y}

theorem compare (hw : ∀ z, 0 ≤ w z) (ht : ∀ z ∈ T, Q z = 0) (hd : Disjoint K T)
    (hs : ∀ y, ∑ z ∈ group X T y, w z ≤ 2*Real.log (9/7))
    {c : ℝ} (hc : ∀ q, F.coeff w Q D q ≤ c * F.coeff w Q D 0)
    {f : Finset Y → ℝ} (hf : ∀ C, 0 ≤ f C) (hm : Monotone f) :
    locked F w Q D K T (fun J => avg fair J (fun M => f (M.image X))) ≤
      ((c * F.coeff w Q D 0) * ∏ z ∈ K, w z) * avg Geo.coin univ f := by
  let g := fun M : Finset Ω => f (M.image X)
  have hg : Monotone g := fun _ _ he => hm (image_mono X he)
  have hh := F.fixed_inclusion Q D K hw hc
  have hh' : 0 ≤ F.massOn w D (fun A => flag (K ⊆ A) * flag (charge Q A = 0)) :=
    sum_nonneg fun _ _ => mul_nonneg (prod_nonneg fun _ _ => hw _)
      (mul_nonneg (flag_nonneg _) (flag_nonneg _))
  exact (dominate F hw ht hd D hg).trans
    (mul_le_mul hh (two_ninths X hw hs f hm)
      (avg_nonneg (kept_valid hw) (fun _ _ => hf _)) (hh'.trans hh))

end Sweep.Neutral
