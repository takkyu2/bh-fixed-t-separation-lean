module

public import Sweep.OrbitPrune

/-! # Passing good ancestry to the cropped tree -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott
set_option synthInstance.maxSize 512

variable {E U Ω : Type} {n m k L : ℕ}

open BoxGrid Chime
open scoped Fin.NatCast
variable {ι : Type} [DecidableEq ι] {p N M H B R a d b K S : ℕ}
  {x y X Z : Point} {z v : Port p N M} {i : Fin (M+1)}
  {T E₀ P : Finset (Port p N M)} {c : Toss ι} {Y : Survey (Port p N M)}

namespace Atlas
variable {F : Atlas ι p N M H} {A : Point → Prop}

variable {ℓ : Layout H} {G : ℕ → Point → Prop} {U : Finset Point}

variable {C : ℕ}

open Cylinder


namespace Layout

variable {l : ℕ}


variable {A₀ : Fin m → Point → Prop} {D : Node → Prop} {w : Node} {j : ℕ}

theorem ascend (hw : chain ℓ.b ℓ.d ℓ.o D k w) (hj : k+j ≤ ℓ.d) :
    chain ℓ.b ℓ.d ℓ.o D (k+j) (up (ℓ.b^j) w) := by
  constructor
  · rw [show ℓ.d-(k+j) = ℓ.d-k-j by omega]
    exact tiles_up ℓ.base_pos (by omega : j ≤ ℓ.d-k) hw.1
  intro i hi
  have ht := hw.2 (j+i) (by omega)
  rw [pow_add,up_mul,← Nat.add_assoc] at ht
  exact ht

theorem prune (hw : chain ℓ.b ℓ.d ℓ.o (Cylinder.pad A₀) k w) (hk : k ≤ ℓ.d) :
    intact ℓ.b (Cylinder.pad (fun j => ℓ.useful (A₀ j))) k w := by
  induction k generalizing w with
  | zero =>
    rw [intact_zero]
    intro j hj
    apply chain_zero ℓ.base_pos (u := j) (A₀ := A₀)
    rw [hj]
    exact hw
  | succ k ih =>
    have ht := hw.now
    rw [intact] at ht ⊢
    rintro ⟨a,b,hab,ha,hb⟩
    exact ht ⟨a,b,hab,
      fun h => ha (ih (hw.down ℓ.base_pos hk (up_below w a) h) (by omega)),
      fun h => hb (ih (hw.down ℓ.base_pos hk (up_below w b) h) (by omega))⟩

theorem rooted_crop (hl : l ≤ ℓ.d) (he : n ≤ l) (i : ℓ.Index l)
    (hx : X ∈ (ℓ.crop he i).nodes k)
    (hr : ℓ.rooted (Cylinder.pad A₀) k X) (hk : k ≤ l) :
    (ℓ.crop he i).rooted (Cylinder.pad (fun j => ℓ.useful (A₀ j))) k X :=
  ⟨hx,fun j hj => by
    change j ≤ l-k at hj
    exact prune (ascend (ℓ := ℓ) hr (by omega : k+j ≤ ℓ.d)) (by omega)⟩

theorem zoned.vacancy_crop [NeZero L] (hz : ℓ.zoned L) (hl : l ≤ ℓ.d) (he : n ≤ l)
    (A₀ : Fin m → Point → Prop) (hk : k ≤ l) :
    (unif (ℓ.Index l)).eval (fun i =>
      (ℓ.crop he i).vacancy4 (Cylinder.pad (fun j => ℓ.useful (A₀ j))) k) ≤
      ℓ.vacancy4 (Cylinder.pad A₀) k := by
  unfold vacancy4
  rw [← hz.parent_eval (hk.trans hl),whole,← area_plot L hl]
  refine (unif _).eval_mono fun i _ => ?_
  have hz' := hz.crop hl he i
  have hk' : k ≤ (ℓ.crop he i).d := hk
  rw [← hz'.parent_eval hk',whole,area,boxLaw,boxLaw,Weighted.push_eval,Weighted.push_eval]
  refine (unif _).eval_mono fun w _ => flag_mono fun hh hr => hh ?_
  apply rooted_crop hl he i _ hr hk
  apply (plot_iff hk').mp
  change coords (wrap L (child ((ℓ.crop he i).sideAt (ℓ.crop he i).d) (ℓ.crop he i).o w)) ∈ _
  rw [hz'.unwrap (child_tiles _ w)]
  exact child_tiles _ _

end Layout
end Atlas
end Mott
