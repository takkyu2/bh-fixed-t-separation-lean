module

public import Sweep.WeekDebris

/-! # A uniform exceptional mass bound for any strip -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott
set_option synthInstance.maxSize 512


variable {τ : Type} {L K p n m k l₀ d N M : ℕ}


variable {X Y : Finset (Site L)} {l u : Fin (m+1)} {x y : Site L}
  {b f : Fin (k+1)} {z : Film (Site L) K n m}
  {r w h s : ℝ} {R : ℕ} {ι : Type} {I : Finset ι}
  {W : ι → Finset (Site L)} {J : ι → Fin (k+1)}


variable [Fintype τ] [NeZero K]
open Calendar Thin Weeks
variable (E : Weeks k l₀ m) (D : Calendar τ l₀ d) (b : Fin (k+1))

namespace Thin
variable (H : Thin L r w h)
include H

theorem litter_bound (hd₀ : 1 ≤ d) (hk : 2 ≤ K) (X : Finset (Site L)) (hd : d ≤ m+1) :
    ∑ z ∈ E.litter D b hk n X, cost r w h z ≤
      X.card * missed (E.sectionLayers b).card m n d (((E.sectionLayers b) \ (portion (E.book D) b).layers)).card r w := by
  let T := E.litter D b hk n X
  let Ex := T.filter (rare d)
  let R := T.filter (fun z => ¬rare d z)
  let A := ((E.sectionLayers b) \ (portion (E.book D) b).layers) ×ˢ (cubicGraph L).near X
  let F := R.filter (fun z => ∃ c ∈ A, c ∈ support z)
  have he : ∑ z ∈ Ex, cost r w h z ≤ (X.card:ℝ) * (((E.sectionLayers b).card:ℝ) * residual m d r) := by
    have ht := H.cost_cover Ex ((E.sectionLayers b) ×ˢ X) (rare d) (by
      intro z hz _
      obtain ⟨hz,he⟩ := mem_filter.mp hz
      obtain ⟨ho,⟨x,hx,j,hj',hj⟩,_⟩ := mem_filter.mp hz
      exact ⟨ho,⟨(j,x),mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,hj'⟩,hx⟩,hj⟩,he⟩)
      (fun x _ => H.exceptional univ x d)
    refine ht.trans_eq ?_
    rw [card_product,Nat.cast_mul]; ring
  have hf : ∑ z ∈ F, cost r w h z ≤ (X.card:ℝ) * ((((E.sectionLayers b) \ (portion (E.book D) b).layers)).card * (7:ℝ) * intensity m r) := by
    have ht := H.cost_cover F A (fun _ => True) (by
      intro z hz _
      obtain ⟨hz,hc⟩ := mem_filter.mp hz
      exact ⟨(mem_filter.mp (mem_filter.mp hz).1).1,hc,trivial⟩)
      (c := intensity m r) (fun x _ => by
        exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          (fun z _ _ => H.cost_nonneg z)).trans (H.dilute _ _))
    have hn : 0 ≤ intensity m r := by unfold intensity; positivity
    refine ht.trans ?_
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hn
    have hc : A.card ≤ (((E.sectionLayers b) \ (portion (E.book D) b).layers)).card * (X.card * 7) :=
      (card_product _ _).le.trans (Nat.mul_le_mul_left _ ((cubicGraph L).near_card cubicGraph_card X))
    have hh : (A.card:ℝ) ≤ ((((E.sectionLayers b) \ (portion (E.book D) b).layers)).card:ℝ) * (X.card * (7:ℝ)) := by exact_mod_cast hc
    exact hh.trans_eq (by ring)
  have hr : ∑ z ∈ R, cost r w h z ≤ ∑ z ∈ F, cost r w h z +
      ∑ z ∈ blinks hk n m X, cost r w h z := by
    apply union_bound_fin H.cost_nonneg
    intro z hz hn
    obtain ⟨hs,he⟩ := mem_filter.mp hz
    rcases E.litter_cover D b hd₀ hk H.large hd hs (left_ne_zero_of_mul hn) with h|h|h
    · exact (he h.2).elim
    · exact Or.inl (mem_filter.mpr ⟨hz,h⟩)
    · exact Or.inr h
  rw [← sum_filter_add_sum_filter_not T (rare d),missed,mul_add,mul_add]
  exact add_le_add he (hr.trans (add_le_add hf (H.blinks_bound hk X)))

end Thin

theorem MeshSize.inside (H : MeshSize s r w l₀) (hn : m ≤ n) :
    missed (E.sectionLayers b).card m n d
      ((E.sectionLayers b) \ (portion (E.book D) b).layers).card r w ≤
      strayCap s r d (D.layersᶜ).card := by
  have hr := H.pos
  have hu := strength_pos
  refine add_le_add ((mul_le_mul (Nat.cast_le.mpr (E.section_size b))
    (residual_le E.lower) (by unfold Thin.residual; positivity) (by positivity)).trans
    (H.tail_rate d)) (add_le_add ?_ ?_)
  · exact mul_le_mul (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (E.skipped D b)) (by norm_num))
      ((intensity_le E.lower).trans H.density) (by unfold intensity; positivity) (by positivity)
  have hw : 0 ≤ w := by linarith [H.lower]
  have h1 : ((m+1:ℕ):ℝ) ≤ ((n+1:ℕ):ℝ) := by exact_mod_cast Nat.succ_le_succ hn
  rw [div_le_iff₀ (by positivity)]
  have hh := mul_le_mul h1 (pow_le_pow_left₀ (mul_nonneg hw hr.le)
    (mul_le_mul_of_nonneg_right H.upper hr.le) 2) (by positivity) (by positivity)
  linarith only [mul_le_mul_of_nonneg_right hh (Real.exp_pos 2).le]


end Mott
