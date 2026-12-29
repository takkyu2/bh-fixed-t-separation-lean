module

public import Sweep.ReserveBag

/-! # A positive density of stationary holes outside a prescribed set of columns -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott
set_option synthInstance.maxSize 512

open Catalogue
variable {S : Type} [Fintype S] [DecidableEq S] {K n m : ℕ} [NeZero K]
  {B : Matrix S S ℝ} {t h h' : ℝ} {G : Vicinity S} {v : ℝ}
  {T : Finset (Cell S m)} {f : Finset (Film S K n m) → ℝ}
  {R : Finset (Film S K n m)}

def awayHoles (K n : ℕ) [NeZero K] (T : Finset (Cell S m)) : Finset (Film S K n m) :=
  (T.image Prod.snd)ᶜ.image (stationary n m (0 : Fin (K+1)))

theorem away_sub (T : Finset (Cell S m)) :
    awayHoles K n T ⊆ defects n m (0 : Fin (K+1)) :=
  image_mono _ (subset_univ _)

theorem away_card (K n : ℕ) [NeZero K] (hT : 2 * #(T.image Prod.snd) ≤ Fintype.card S) :
    Fintype.card S ≤ 2 * #(awayHoles K n T) := by
  rw [awayHoles,card_image_of_injective _ (stationary_inj _ (by simp)),card_compl]
  omega

theorem away_support (G : Vicinity S) (T : Finset (Cell S m)) :
    ∀ p ∈ awayHoles K n T, Disjoint T ((catalog G K n m).supp p) := by
  intro p hp
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
  change Disjoint T (support _)
  rw [stationary_support (by simp)]
  refine disjoint_left.mpr ?_
  rintro ⟨j,y⟩ hy he
  exact mem_compl.mp hx (mem_image.mpr ⟨(j,y),hy,mem_column.mp he⟩)

theorem Dilute.reserve_mean (H : Dilute G K n m B t) (hh : |h| ≤ 1/8)
    (hr : R ⊆ defects n m (0 : Fin (K+1))) :
    #R * Real.exp (-elapsed n m t) ≤
      (catalog G K n m).mean (closedW B h t) (Catalogue.mark R) univ := by
  let F := catalog G K n m
  have hh' : |h| ≤ 3/8 := by linarith
  have hc := (defects_candidates H.hood H.diag hh' H.step (by simp : (0:Fin (K+1)).val ≠ 1)
    (n := n)).restrict hr
  refine F.mean_mark_lower (H.nonneg _) hc.sub (Real.exp_pos _).le ?_ (H.cost hh')
  intro p hp
  rw [defect_weight H.diag (hr hp)]
  have he : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) he _)
    (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_nat_mul,← Real.exp_add,Real.exp_le_exp]
  have hu : ((F.ban p).card:ℝ) ≤ elapsed n m t/32 := by
    have hi := hc.few p hp
    change ((F.ban p).card:ℝ) ≤ _ at hi
    linarith [H.low,Nat.cast_nonneg (α := ℝ) (m+1)]
  have ha : atom h (0:Fin (K+1)).val + 1/32 ≤ 1 := by
    simp [atom]; linarith [(abs_le.mp hh).2]
  have hb : 0 ≤ elapsed n m t := by linarith [H.beta]
  linarith only [hu,mul_le_mul_of_nonneg_left ha hb]

end Mott
