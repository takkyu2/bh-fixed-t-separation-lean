module

public import Sweep.StripLaw

/-! # Only objects meeting the physical subinterval can spoil its clock tests -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott
set_option synthInstance.maxSize 512

variable {L K n m : ℕ} [NeZero K] {r w h : ℝ}
open Equiv
variable {d : ℕ} {e f : Edge L} {j l : Fin (m+1)}

variable {ι : Type} {I : Finset ι} {X Y : Finset (Site L)} {W : ι → Finset (Site L)}
  {R : ℕ} {s : ℝ}

variable {τ : Type} [Fintype τ] [DecidableEq τ]



namespace Calendar
variable (B : Calendar τ m d)

def initialLayers := univ.filter B.inside

omit [Fintype τ] [DecidableEq τ] in
theorem earlier {u : Fin (m+1)} (hj : B.inside j) (hu : u ≤ j) : B.inside u := by
  rcases hj with rfl | ⟨a,ha⟩
  · exact .inl (le_antisymm hu (Fin.zero_le _))
  exact .inr ⟨a,hu.trans ha⟩

def debris (hk : 2 ≤ K) (n : ℕ) (X : Finset (Site L)) :=
  ((particles L K n m).objects univ).filter fun z =>
    B.part X z ∧ z ∉ launches hk n d B.layers (touches X)

omit [DecidableEq τ] in
theorem debris_cover (hk : 2 ≤ K) (hL : 3 ≤ L) (hd : d ≤ m+1)
    {X : Finset (Site L)}
    {z : Film (Site L) K n m} (hz : z ∈ B.debris hk n X) (hw : localRate r w h z ≠ 0) :
    (visible X z ∧ Thin.rare d z) ∨
    (∃ c ∈ (B.initialLayers \ B.layers) ×ˢ (cubicGraph L).near X, c ∈ support z) ∨ z ∈ blinks hk n m X := by
  obtain ⟨_,hv,hn⟩ := mem_filter.mp hz
  by_cases he : Thin.rare d z
  · exact Or.inl ⟨by obtain ⟨x,hx,j,_,hj⟩ := hv; exact ⟨x,hx,j,hj⟩,he⟩
  right
  by_cases hf : ∃ c ∈ (B.initialLayers \ B.layers) ×ˢ (cubicGraph L).near X, c ∈ support z
  · exact Or.inl hf
  right
  obtain ⟨x,hx,j,hj',hj⟩ := hv
  have hn' (l : Fin (m+1)) (v : Site L) (hv : v ∈ (cubicGraph L).hood x)
      (ht : (l,v) ∈ support z) (hl : l ≤ j) : l ∈ B.layers := by
    by_contra hn''
    exact hf ⟨(l,v),mem_product.mpr ⟨mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,B.earlier hj' hl⟩,hn''⟩,
      (cubicGraph L).mem_near.mpr ⟨x,hx,hv⟩⟩,ht⟩
  have hc := closed_of_ne hw
  have hr : Routed (cubicGraph L) z := film_routed (supported_traffic _) hw
  unfold Thin.rare at he
  push Not at he
  have hi := unit_around_two hc hr (he.2.trans_le hd) he.1 hj
    (fun v hv ht => B.zero_out (hn' _ v hv ht (Fin.zero_le _)))
  obtain ⟨P,hp,hfit⟩ := Trip.extract hc hi he.1
  obtain ⟨e,hs,ht⟩ := hfit.neighbor hp hL hw
  rw [hfit.support_eq hp,Trip.mem_area] at hj
  have hv : e ∈ touches X := by
    rw [mem_touches,hs,ht]
    rcases hj.2 with rfl|rfl <;> tauto
  have ha : P.a.1 ∈ B.layers := hn' _ x ((cubicGraph L).self x)
    (by rw [hfit.support_eq hp,Trip.mem_area]; exact ⟨⟨le_rfl,hj.1.1.trans hj.1.2⟩,hj.2⟩) hj.1.1
  have hsz : P.area.card < d := by rw [← hfit.support_eq hp]; exact he.2
  have hfilm := hfit.eq_film hp hk
  rcases Trip.reconstruct hp hs ht hsz with hb|⟨u,hb⟩
  · exact mem_image.mpr ⟨(e,P.a),mem_product.mpr ⟨hv,mem_univ _⟩,
      (congrArg (fun R : Trip (Site L) n m => R.film hk) hb).symm.trans hfilm.symm⟩
  exact (hn (mem_launches.mpr ⟨_,ha,e,hv,u,
    (congrArg (fun R : Trip (Site L) n m => R.film hk) hb).symm.trans hfilm.symm⟩)).elim

omit [DecidableEq τ] in
theorem launch_part (hk : 2 ≤ K) (hL : 3 ≤ L) {z : Film (Site L) K n m}
    (hz : z ∈ launches hk n d B.layers (touches X)) : B.part X z := by
  obtain ⟨j,hj,e,he,u,rfl⟩ := mem_launches.mp hz
  obtain ⟨t,rfl⟩ := B.mem_layers.mp hj
  exact B.bell_part hk hL (e := ⟨e,he⟩) (t := t) (u := u)

omit [DecidableEq τ] in
theorem prefix_fail (hk : 2 ≤ K) (hL : 3 ≤ L) {X : Finset (Site L)} {test : Clock τ X → Prop}
    {A : Finset (Film (Site L) K n m)} (hA : A ∈ (particles L K n m).bags univ)
    (hf : ¬ B.prefixPass hk hL X test A) :
    ¬ (B.grid hk hL n X).accepts test (A ∩ launches hk n d B.layers (touches X)) ∨
      ∃ z ∈ A, z ∈ B.debris hk n X := by
  by_cases hh : ∃ z ∈ A, z ∈ B.debris hk n X
  · exact Or.inr hh
  left
  have he : A.filter (B.part X) = A ∩ launches hk n d B.layers (touches X) := by
    ext z; rw [mem_filter,mem_inter]
    refine and_congr_right fun hz => ⟨fun hv => ?_,B.launch_part hk hL⟩
    exact by_contra fun hn => hh ⟨z,hz,mem_filter.mpr
      ⟨((Catalogue.mem_bags _).mp hA).1 hz,hv,hn⟩⟩
  unfold prefixPass at hf
  rwa [he] at hf


end Calendar

namespace Thin
def missed (a m n d b : ℕ) (r w : ℝ) :=
  (a:ℝ) * residual m d r + (b * (7:ℝ) * intensity m r +
    12 * ((m+1:ℕ):ℝ) * (w*r)^2 * Real.exp 2 / ((n+1:ℕ):ℝ))

variable (H : Thin L r w h)
include H

omit [DecidableEq τ] in
theorem debris_bound (hk : 2 ≤ K) (X : Finset (Site L)) (hd : d ≤ m+1)
    (B : Calendar τ m d) :
    ∑ z ∈ B.debris hk n X, cost r w h z ≤
      X.card * missed B.initialLayers.card m n d ((B.initialLayers \ B.layers)).card r w := by
  let T := B.debris hk n X
  let E := T.filter (rare d)
  let R := T.filter (fun z => ¬rare d z)
  let A := (B.initialLayers \ B.layers) ×ˢ (cubicGraph L).near X
  let F := R.filter (fun z => ∃ c ∈ A, c ∈ support z)
  have he : ∑ z ∈ E, cost r w h z ≤ (X.card:ℝ) * ((B.initialLayers.card:ℝ) * residual m d r) := by
    have ht := H.cost_cover E (B.initialLayers ×ˢ X) (rare d) (by
      intro z hz _
      obtain ⟨hz,he⟩ := mem_filter.mp hz
      obtain ⟨ho,⟨x,hx,j,hj',hj⟩,_⟩ := mem_filter.mp hz
      exact ⟨ho,⟨(j,x),mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,hj'⟩,hx⟩,hj⟩,he⟩)
      (fun x _ => H.exceptional univ x d)
    refine ht.trans_eq ?_
    rw [card_product,Nat.cast_mul]; ring
  have hf : ∑ z ∈ F, cost r w h z ≤ (X.card:ℝ) * (((B.initialLayers \ B.layers)).card * (7:ℝ) * intensity m r) := by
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
    have hc : A.card ≤ ((B.initialLayers \ B.layers)).card * (X.card * 7) :=
      (card_product _ _).le.trans (Nat.mul_le_mul_left _ ((cubicGraph L).near_card cubicGraph_card X))
    have hh : (A.card:ℝ) ≤ (((B.initialLayers \ B.layers)).card:ℝ) * (X.card * (7:ℝ)) := by exact_mod_cast hc
    exact hh.trans_eq (by ring)
  have hr : ∑ z ∈ R, cost r w h z ≤ ∑ z ∈ F, cost r w h z +
      ∑ z ∈ blinks hk n m X, cost r w h z := by
    apply union_bound_fin H.cost_nonneg
    intro z hz hn
    obtain ⟨hs,he⟩ := mem_filter.mp hz
    rcases B.debris_cover hk H.large hd hs (left_ne_zero_of_mul hn) with h|h|h
    · exact (he h.2).elim
    · exact Or.inl (mem_filter.mpr ⟨hz,h⟩)
    · exact Or.inr h
  rw [← sum_filter_add_sum_filter_not T (rare d),missed,mul_add,mul_add]
  exact add_le_add he (hr.trans (add_le_add hf (H.blinks_bound hk X)))

end Thin
end Mott

