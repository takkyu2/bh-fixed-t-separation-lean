module

public import Sweep.Confined

/-! # Local control of errant components without privileging time zero -/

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


open Calendar
variable [Fintype τ] [NeZero K]

namespace Weeks
variable (E : Weeks k l₀ m) (D : Calendar τ l₀ d) (b : Fin (k+1))


omit [Fintype τ] in
theorem two_in_hood (hz : Closed z) (hr : Routed (cubicGraph L) z)
    (hs : (support z).card < m+1) (ht : (moving z).card = 2)
    (hx : (l,x) ∈ support z) (hy : (u,y) ∈ support z) : y ∈ (cubicGraph L).hood x := by
  obtain ⟨e,f,hn,he,_,ha,_⟩ := two_order hz ht
  have hb : fromSite f ∈ (cubicGraph L).hood (fromSite e) := by
    rw [← ha]; exact hr _ _ _ _
  have hh {i v} (h : (i,v) ∈ support z) : v = fromSite e ∨ v = fromSite f :=
    or_iff_not_imp_left.mpr fun hf => by_contra fun h' => outside_pair hz hs hn he hf h' i h
  rcases hh hx with rfl|rfl <;> rcases hh hy with rfl|rfl <;>
    first | exact (cubicGraph L).self _ | exact hb | exact (cubicGraph L).flip hb

def litter (hk : 2 ≤ K) (n : ℕ) (X : Finset (Site L)) :=
  ((particles L K n m).objects univ).filter fun z =>
    E.part b X z ∧ z ∉ launches hk n d (portion (E.book D) b).layers (touches X)

theorem litter_cover (hd₀ : 1 ≤ d) (hk : 2 ≤ K) (hL : 3 ≤ L) (hd : d ≤ m+1)
    {X : Finset (Site L)}
    {z : Film (Site L) K n m} (hz : z ∈ E.litter D b hk n X) (hw : localRate r w h z ≠ 0) :
    (visible X z ∧ Thin.rare d z) ∨
    (∃ c ∈ ((E.sectionLayers b) \ (portion (E.book D) b).layers) ×ˢ (cubicGraph L).near X, c ∈ support z) ∨ z ∈ blinks hk n m X := by
  obtain ⟨ho,hv,hn⟩ := mem_filter.mp hz
  by_cases he : Thin.rare d z
  · exact Or.inl ⟨by obtain ⟨x,hx,j,_,hj⟩ := hv; exact ⟨x,hx,j,hj⟩,he⟩
  right
  by_cases hf : ∃ c ∈ ((E.sectionLayers b) \ (portion (E.book D) b).layers) ×ˢ (cubicGraph L).near X, c ∈ support z
  · exact Or.inl hf
  right
  obtain ⟨x,hx,j,hj',hj⟩ := hv
  have hc := closed_of_ne hw
  have hr : Routed (cubicGraph L) z := film_routed (supported_traffic _) hw
  unfold Thin.rare at he
  push Not at he
  have hn' := E.confined D hd₀ ho hj hj' (by
    intro y u hy hs
    by_contra hnot
    have hu := two_in_hood hc hr (he.2.trans_le hd) he.1 hj hy
    exact hf ⟨(u,y),mem_product.mpr ⟨mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,hs⟩,hnot⟩,
      (cubicGraph L).mem_near.mpr ⟨x,hx,hu⟩⟩,hy⟩)
  have hi := unit_around_two hc hr (he.2.trans_le hd) he.1 hj
    (fun y _ hy => (portion (E.book D) b).zero_out (hn' _ y hy))
  obtain ⟨P,hp,hfit⟩ := Trip.extract hc hi he.1
  obtain ⟨e,hs,ht⟩ := hfit.neighbor hp hL hw
  rw [hfit.support_eq hp,Trip.mem_area] at hj
  have hv : e ∈ touches X := by
    rw [mem_touches,hs,ht]
    rcases hj.2 with rfl|rfl <;> tauto
  have ha : P.a.1 ∈ (portion (E.book D) b).layers := hn' _ x
    (by rw [hfit.support_eq hp,Trip.mem_area]; exact ⟨⟨le_rfl,hj.1.1.trans hj.1.2⟩,hj.2⟩)
  have hsz : P.area.card < d := by rw [← hfit.support_eq hp]; exact he.2
  have hfilm := hfit.eq_film hp hk
  rcases Trip.reconstruct hp hs ht hsz with hb|⟨u,hb⟩
  · exact mem_image.mpr ⟨(e,P.a),mem_product.mpr ⟨hv,mem_univ _⟩,
      (congrArg (fun R : Trip (Site L) n m => R.film hk) hb).symm.trans hfilm.symm⟩
  exact (hn (mem_launches.mpr ⟨_,ha,e,hv,u,
    (congrArg (fun R : Trip (Site L) n m => R.film hk) hb).symm.trans hfilm.symm⟩)).elim

theorem launch_part (hk : 2 ≤ K) (hL : 3 ≤ L) {z : Film (Site L) K n m}
    (hz : z ∈ launches hk n d (portion (E.book D) b).layers (touches X)) : E.part b X z := by
  obtain ⟨j,hj,e,he,u,rfl⟩ := mem_launches.mp hz
  obtain ⟨t,rfl⟩ := (portion (E.book D) b).mem_layers.mp hj
  exact E.bell_part (E.book D) D b rfl hk hL (e := ⟨e,he⟩) (t := t) (u := u)

theorem local_fail (hk : 2 ≤ K) (hL : 3 ≤ L) {X : Finset (Site L)} {test : Clock τ X → Prop}
    {A : Finset (Film (Site L) K n m)} (hA : A ∈ (particles L K n m).bags univ)
    (hf : ¬ E.pass (E.book D) b hk hL X test A) :
    ¬ ((portion (E.book D) b).grid hk hL n X).accepts test (A ∩ launches hk n d (portion (E.book D) b).layers (touches X)) ∨
      ∃ z ∈ A, z ∈ E.litter D b hk n X := by
  by_cases hh : ∃ z ∈ A, z ∈ E.litter D b hk n X
  · exact Or.inr hh
  left
  have he : A.filter (E.part b X) = A ∩ launches hk n d (portion (E.book D) b).layers (touches X) := by
    ext z; rw [mem_filter,mem_inter]
    refine and_congr_right fun hz => ⟨fun hv => ?_,E.launch_part D b hk hL⟩
    exact by_contra fun hn => hh ⟨z,hz,mem_filter.mpr
      ⟨((Catalogue.mem_bags _).mp hA).1 hz,hv,hn⟩⟩
  unfold pass at hf
  rwa [he] at hf



end Weeks
end Mott
