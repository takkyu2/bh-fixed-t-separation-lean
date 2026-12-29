module

public import Sweep.TimeRoot

/-! # Averaging only over roots in long orbits -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott.Wind
set_option synthInstance.maxSize 512

open BoxGrid Atlas

variable {L H l p g u z m : ℕ} [NeZero L] [NeZero p]
  {ℓ : Layout H} {ζ γ s r w : ℝ}


def uniformMarked {S ι : Type} [Fintype S] [Fintype ι] (ξ ζ : ℝ) (A : ι → Weighted S)
    (q : Tip S p) := (unif (Fin p)).eval fun a => markedBox ξ ζ A a q

theorem marked_lower {S ι : Type} [Fintype S] [Fintype ι] (ξ ζ : ℝ) (A : ι → Weighted S)
    (a : Fin p) (q : Tip S p) :
    2*ξ*markedBox ξ ζ A a q ≤ uniformMarked ξ ζ A q := by
  have hn (b : Fin p) : 0 ≤ oneBox ζ A b q := Weighted.event_nonneg _ _
  have hm (b : Fin p) : 0 ≤ markedBox ξ ζ A b q := by unfold markedBox; split; exact hn b; exact le_rfl
  rw [markedBox]
  split
  next h =>
    rw [uniformMarked,unif_eval,Fintype.card_fin,le_div_iff₀ (Nat.cast_pos.mpr (NeZero.pos _)),
      mul_right_comm]
    refine (mul_le_mul_of_nonneg_right h.le (hn a)).trans ?_
    rw [← nsmul_eq_mul,← sum_const]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ (orbit q.2 a))
      (f := fun b => markedBox ξ ζ A b q) (fun b _ _ => hm b))
    refine le_of_eq (sum_congr rfl fun b hb => ?_)
    have he := (mem_filter.mp hb).2
    have e : orbit q.2 b = orbit q.2 a := by
      ext i
      simp only [orbit,mem_filter,mem_univ,true_and]
      exact ⟨fun hx => he.trans hx,fun hx => he.symm.trans hx⟩
    rw [markedBox,e,ite_eq_left h,orbit_box ζ A q he]
  rw [mul_zero]
  exact Weighted.eval_nonneg _ fun _ _ => hm _

def DenseAverage (L m : ℕ) (r w γ ζ ξ : ℝ) [NeZero L] (ℓ : Layout H) (l : ℕ) :=
  ∀ᶠ n : ℕ in atTop, ∀ v : ℝ,
    ∀ P : MeshLaw (L^3) ((n+1)*(m+1)) (cubicRates L r) v (w / ((n+1:ℕ):ℝ)),
    P.Projected (L^3) (price L) → γ ≤ P.law.eval (uniformMarked ξ ζ (ℓ.area L l))

omit [NeZero p] in
theorem LargeBox.dense (h : LargeBox L m r w γ ζ ℓ l) (hz : ℓ.zoned L)
    (hl : l ≤ ℓ.d) (hp : ((L^3:ℕ):ℝ) ≤ coverCost ℓ.b * ℓ.space)
    (hγ : 0 < γ) (hζ : ζ < 1) :
    DenseAverage L m r w (densityGain ℓ γ ζ / 4 * γ) ζ (densityGain ℓ γ ζ / 4) ℓ l := by
  filter_upwards [h.mark hz hl hp hγ hζ] with n hn
  intro v P hP
  obtain ⟨a,ha⟩ := hn v P hP
  have hg := densityGain_pos ℓ hγ hζ
  have ht := P.law.eval_mono fun q _ =>
    marked_lower (densityGain ℓ γ ζ / 4) ζ (ℓ.area L l) a q
  rw [Weighted.eval_mul] at ht
  refine (le_of_eq ?_).trans ((mul_le_mul_of_nonneg_left ha (by positivity)).trans ht)
  ring

end Mott.Wind

namespace Mott.Recut
open Wind
variable {K n m p L : ℕ} (l : Fin (m+1))

theorem size_moved (π : Reel p n m) (a : Fin p) :
    (orbit (turn (move l _ π)) (offsetPerm π (l,0) a)).card ≤ (orbit (turn π) a).card := by
  refine card_le_card_of_injOn (offsetPerm π (l,0)).symm ?_ (offsetPerm π (l,0)).symm.injective.injOn
  intro b hb
  obtain ⟨y,rfl⟩ := (offsetPerm π (l,0)).surjective b
  rw [Equiv.symm_apply_apply]
  refine mem_filter.mpr ⟨mem_univ _,(dial_section π _ _).mp ?_⟩
  exact (section_moved l π a _ (mem_filter.mp hb).2).trans (mark_same π (l,0) y).symm

variable {τ ι : Type} [NeZero K] [NeZero p] {d : ℕ} (B₀ : Book τ L K n m p d)
  [Fintype ι]

theorem average_marked (A : ι → Weighted (Site L)) (ξ ζ : ℝ) (π : Reel p n m) :
    expandTip (uniformMarked ξ ζ A) (initial (move l _ B₀.z)) (turn (move l _ π)) =
    (unif (Fin p)).eval (fun a => markedBox ξ ζ A (offsetPerm π (l,0) a) (entry l B₀ π)) := by
  rw [observed,uniformMarked]
  exact (unif_equiv (offsetPerm π (l,0)) (fun a => markedBox ξ ζ A a (entry l B₀ π))).symm

end Mott.Recut

