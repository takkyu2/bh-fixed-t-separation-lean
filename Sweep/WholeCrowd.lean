module

public import Sweep.MiddleLabel

/-! # Spatial averaging with repeated occupancies and auxiliary cut labels -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott.Marked
set_option synthInstance.maxSize 512

open BoxGrid Atlas
variable {L H p J : ℕ} [NeZero L] {ℓ : Layout H}


theorem part_eval (hz : ℓ.zoned L) (f : Site L → ℝ) (hf : ∀ z, 0 ≤ f z) :
    (ℓ.whole L).eval f ≤ (∑ s, f s) / ℓ.space := by
  rw [Layout.whole_eval,← sum_image (f := f) (g := wrap L)
    (fun _ hx _ hy he => hz.inj hx hy he)]
  exact div_le_div_of_nonneg_right (sum_le_sum_of_subset_of_nonneg
    (subset_univ _) (fun x _ _ => hf x)) ℓ.space_pos.le

theorem seats_bound (hz : ℓ.zoned L) {E : Type} (e : Fin p ↪ E) (D : Finset E)
    (u : Occ (Site L) p) :
    (ℓ.whole L).eval (fun s => ∑ i ∈ seatsAt u s, flag (e i ∈ D)) ≤
      D.card / ℓ.space := by
  refine (part_eval hz _ (fun _ => sum_nonneg fun _ _ => flag_nonneg _)).trans ?_
  rw [seats_sum u (fun i => flag (e i ∈ D)),flag_count]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr
    (card_le_card_of_injOn e (fun _ hx => (mem_filter.mp hx).2)
      (fun _ _ _ _ h => e.injective h))) ℓ.space_pos.le

def loadFee (R a : ℕ) (D : ℝ) := ((↑((2*R+1)^3:ℕ)):ℝ) / a + 1 / D

theorem whole_crowd (hz : ℓ.zoned L) (u : Occ (Site L) p) (R a : ℕ) (D : ℝ) (hd : 0 < D) :
    (ℓ.whole L).eval
      (fun s => (number u s:ℝ) * (crowd u R s / (a:ℝ)) + (number u s:ℝ)^2 / D) ≤
      loadFee R a D * (∑ x, (number u x:ℝ)^2) / ℓ.space := by
  refine (part_eval hz _ (fun _ => by positivity)).trans
    (div_le_div_of_nonneg_right ?_ ℓ.space_pos.le)
  simp_rw [mul_div_assoc',sum_add_distrib,← sum_div]
  unfold loadFee
  rw [add_mul,div_mul_eq_mul_div,div_mul_eq_mul_div,one_mul]
  exact add_le_add_left (div_le_div_of_nonneg_right (crowd_bound _ _) (by positivity)) _

omit [NeZero L] in
theorem diff_seats (u : Occ (Site L) p) (s : Site L) (a t : ℕ) (f : Wiring p) :
    count a s (place u) f - count t s (place u) f =
      ∑ i ∈ seatsAt u s, (flag (Long a f i) - flag (Long t f i)) := by
  simp [count,seatsAt,sum_sub_distrib,sum_filter]

end Mott.Marked

