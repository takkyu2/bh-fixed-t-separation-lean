module

public import Sweep.WeekRate
public import Sweep.TimeBudget

/-! # Simultaneous tests in separated spatial or temporal windows -/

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
open Weeks Calendar Catalogue
variable (E : Weeks k l₀ m) (D : Calendar τ l₀ d)

omit [NeZero K] in
theorem Weeks.Split.disjoint_pool (hk : 2 ≤ K) (hL : 3 ≤ L)
    (hr : 1 ≤ R) (hs : Split R I W J) {i j} (hi : i ∈ I) (hj : j ∈ I) (hn : i ≠ j) :
    Disjoint (launches hk n d (portion (E.book D) (J i)).layers (touches (W i)))
      (launches hk n d (portion (E.book D) (J j)).layers (touches (W j))) := by
  refine disjoint_left.mpr fun z hz hu => ?_
  obtain ⟨l,hl,e,he,u,rfl⟩ := mem_launches.mp hz
  obtain ⟨v,hv,f,hf,w,hw⟩ := mem_launches.mp hu
  obtain ⟨rfl,h₁,_⟩ := ring_inj hk hL ((portion (E.book D) (J j)).safe hv)
    ((portion (E.book D) (J i)).safe hl) hw
  rcases hs _ hi _ hj hn with ht|ht
  · exact disjoint_left.mp (ht.edges hr) he hf
  obtain ⟨t,ht₁⟩ := (portion (E.book D) (J i)).mem_layers.mp hl
  obtain ⟨s,ht₂⟩ := (portion (E.book D) (J j)).mem_layers.mp hv
  have hh : (E.book D).layer (J i,t) = (E.book D).layer (J j,s) :=
    ht₁.trans (h₁.symm.trans ht₂.symm)
  have heq : J i = J j := congrArg Prod.fst ((E.book D).layer.injective hh)
  rw [heq] at ht
  unfold Cylinder.Gap at ht; omega

namespace Thin
variable (H : Thin L r w h)
include H

theorem interval_windows (hd₀ : 1 ≤ d) (hk : 2 ≤ K) (hd : d ≤ m+1)
    (hsep : Split R I W J) (hr : 1 ≤ R) (ht : 2*R ≤ l₀+1)
    (hs : 0 ≤ s) (hs' : 2*s ≤ R)
    (test : ι → Finset (Film (Site L) K n m) → Prop)
    (free : ∀ i ∈ I, Real.exp (2*s) *
      proposal (localRate r w h) (launches hk n d (portion (E.book D) (J i)).layers (touches (W i))) (fun B => flag (test i B)) ≤
      freeZ (localRate r w h) (launches hk n d (portion (E.book D) (J i)).layers (touches (W i))))
    (hcost : ∀ i ∈ I, lossFactor m d r *
      ((portion (E.book D) (J i)).layers.card * ((touches (W i)).card * bellRate n d r w)) ≤ 1)
    (hstray : ∀ i ∈ I, Real.exp (2*s) *
      ((W i).card * missed (E.sectionLayers (J i)).card m n d ((E.sectionLayers (J i)) \ (portion (E.book D) (J i)).layers).card r w) ≤ 1) :
    (particles L K n m).Windows univ (localRate r w h) (intensity m r)
      (lossFactor m d r) s I (fun i => launches hk n d (portion (E.book D) (J i)).layers (touches (W i)))
      (fun i => E.litter D (J i) hk n (W i)) test := by
  refine ⟨hs,H.sparse,?_,?_,?_,?_,free,?_,?_⟩
  · exact fun _ hi _ hj he => hsep.disjoint_pool E D hk H.large hr hi hj he
  · intro i _ z hz
    obtain ⟨j,hj,e,_,u,rfl⟩ := mem_launches.mp hz
    exact ring_object hk H.large e ((portion (E.book D) (J i)).safe hj) u
  · intro i _ z hz
    obtain ⟨j,hj,e,_,u,rfl⟩ := mem_launches.mp hz
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (ring_ban hk H.large e ((portion (E.book D) (J i)).safe hj) u))
      (by unfold intensity; positivity)
  · intro i hi
    rw [launches_sum hk H.large _ (fun _ => (portion (E.book D) (J i)).safe)]
    exact hcost i hi
  · intro p hp
    have ha := ((Catalogue.mem_objects _).mp hp).2
    exact hsep.budget (E := E) (A := support p) ht ha (fun i => p ∈ E.litter D (J i) hk n (W i))
      (fun _ _ hi => (mem_filter.mp hi).2.1) (mul_nonneg (by norm_num) hs) hs'
  intro i hi
  exact (mul_le_mul_of_nonneg_left (H.litter_bound E D (J i) hd₀ hk (W i) hd)
    (Real.exp_pos _).le).trans (hstray i hi)


end Thin
end Mott
