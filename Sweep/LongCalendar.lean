module

public import Sweep.Debris

/-! # Extending a finite schedule to a longer cylinder -/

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
open Thin Filter
open scoped Topology

variable {b Q V : ℕ} {q : ℝ}

open Calendar Catalogue

variable {l₀ : ℕ}


def Calendar.extend (B : Calendar τ l₀ d) (h : l₀ ≤ m) : Calendar τ m d where
  layer := B.layer.trans (Fin.castLEEmb (Nat.succ_le_succ h))
  start t := by
    intro he
    exact B.start t (Fin.ext (congrArg (@Fin.val (m+1)) he))
  room t := (B.room t).trans h

namespace Calendar
variable (B : Calendar τ l₀ d) (hm : l₀ ≤ m)

omit [DecidableEq τ] [Fintype τ] in
theorem initial_size : (B.extend hm).initialLayers.card ≤ l₀+1 := by
  let f := Fin.castLEEmb (Nat.succ_le_succ hm)
  have hs : (B.extend hm).initialLayers ⊆ univ.map f := by
    intro x hx
    have hb : x.val < l₀+1 := by
      rcases (mem_filter.mp hx).2 with rfl|⟨a,ha⟩
      · simp
      exact lt_of_le_of_lt (show x.val ≤ (B.layer a).val from ha) (B.layer a).isLt
    exact mem_map.mpr ⟨⟨x.val,hb⟩,mem_univ _,Fin.ext rfl⟩
  exact (card_le_card hs).trans_eq (by simp)

omit [DecidableEq τ] in
theorem skipped : ((B.extend hm).initialLayers \ (B.extend hm).layers).card ≤ (B.layersᶜ).card := by
  have hs : (B.extend hm).layers ⊆ (B.extend hm).initialLayers := by
    intro j hj
    obtain ⟨t,rfl⟩ := (B.extend hm).mem_layers.mp hj
    exact mem_filter.mpr ⟨mem_univ _,.inr ⟨t,le_rfl⟩⟩
  rw [card_sdiff_of_subset hs,card_compl,(B.extend hm).layers_card,B.layers_card,Fintype.card_fin]
  exact Nat.sub_le_sub_right (B.initial_size hm) _

end Calendar

namespace Thin

theorem intensity_le (hm : l₀ ≤ m) : intensity m r ≤ intensity l₀ r := by
  unfold intensity
  gcongr

theorem residual_le (hm : l₀ ≤ m) : residual m d r ≤ residual l₀ d r := by
  unfold residual
  gcongr

end Thin

omit [DecidableEq τ] in
theorem MeshSize.before (H : MeshSize s r w l₀) (hn : m ≤ n)
    (B : Calendar τ l₀ d) (hm : l₀ ≤ m) :
    missed (B.extend hm).initialLayers.card m n d
      ((B.extend hm).initialLayers \ (B.extend hm).layers).card r w ≤
      strayCap s r d (B.layersᶜ).card := by
  have hr := H.pos
  have hu := strength_pos
  refine add_le_add ((mul_le_mul (Nat.cast_le.mpr (B.initial_size hm))
    (residual_le hm) (by unfold Thin.residual; positivity) (by positivity)).trans
    (H.tail_rate d)) (add_le_add ?_ ?_)
  · exact mul_le_mul (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (B.skipped hm)) (by norm_num))
      ((intensity_le hm).trans H.density) (by unfold intensity; positivity) (by positivity)
  have hw : 0 ≤ w := by linarith [H.lower]
  have h1 : ((m+1:ℕ):ℝ) ≤ ((n+1:ℕ):ℝ) := by exact_mod_cast Nat.succ_le_succ hn
  rw [div_le_iff₀ (by positivity)]
  have hh := mul_le_mul h1 (pow_le_pow_left₀ (mul_nonneg hw hr.le)
    (mul_le_mul_of_nonneg_right H.upper hr.le) 2) (by positivity) (by positivity)
  linarith only [mul_le_mul_of_nonneg_right hh (Real.exp_pos 2).le]

namespace Thin
variable (H : Thin L r w h)
include H
omit [DecidableEq τ] in
theorem prefix_windows (B : Calendar τ m d) (hk : 2 ≤ K) (hd : d ≤ m+1)
    (hsep : spaced R I W) (hr : 1 ≤ R)
    (hs : 0 ≤ s) (hs' : 2*s ≤ R)
    (test : ι → Finset (Film (Site L) K n m) → Prop)
    (free : ∀ i ∈ I, Real.exp (2*s) *
      proposal (localRate r w h) (launches hk n d B.layers (touches (W i))) (fun B => flag (test i B)) ≤
      freeZ (localRate r w h) (launches hk n d B.layers (touches (W i))))
    (hcost : ∀ i ∈ I, lossFactor m d r *
      (B.layers.card * ((touches (W i)).card * bellRate n d r w)) ≤ 1)
    (hstray : ∀ i ∈ I, Real.exp (2*s) *
      ((W i).card * missed B.initialLayers.card m n d (B.initialLayers \ B.layers).card r w) ≤ 1) :
    (particles L K n m).Windows univ (localRate r w h) (intensity m r)
      (lossFactor m d r) s I (fun i => launches hk n d B.layers (touches (W i)))
      (fun i => B.debris hk n (W i)) test := by
  refine ⟨hs,H.sparse,?_,?_,?_,?_,free,?_,?_⟩
  · exact fun i hi j hj he =>
      disjoint_launches hk H.large (fun _ => B.safe) ((hsep i hi j hj he).edges hr)
  · intro i _ z hz
    obtain ⟨j,hj,e,_,u,rfl⟩ := mem_launches.mp hz
    exact ring_object hk H.large e (B.safe hj) u
  · intro i _ z hz
    obtain ⟨j,hj,e,_,u,rfl⟩ := mem_launches.mp hz
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (ring_ban hk H.large e (B.safe hj) u))
      (by unfold intensity; positivity)
  · intro i hi
    rw [launches_sum hk H.large _ (fun _ => B.safe)]
    exact hcost i hi
  · intro p hp
    have ha := ((Catalogue.mem_objects _).mp hp).2
    exact hsep.budget (A := support p) ha (fun i => p ∈ B.debris hk n (W i))
      (fun i _ hi => by
        obtain ⟨x,hx,l,_,hl⟩ := (mem_filter.mp hi).2.1
        exact ⟨x,hx,l,hl⟩) (mul_nonneg (by norm_num) hs) hs'
  intro i hi
  exact (mul_le_mul_of_nonneg_left (H.debris_bound hk (W i) hd B)
    (Real.exp_pos _).le).trans (hstray i hi)

end Thin
end Mott

