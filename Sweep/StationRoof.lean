module

public import Sweep.StationShadow

/-! # A single wiring event uniform over all deletions of short cycles -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott
set_option synthInstance.maxSize 512

variable {E U Ω : Type} {n m k L : ℕ}

open BoxGrid Chime
open scoped Fin.NatCast
variable {ι : Type} [DecidableEq ι] {p N M H B R W a d b K S : ℕ}
  {x y X Z : Point} {z v : Port p N M} {i : Fin (M+1)}
  {T E₀ P : Finset (Port p N M)} {c : Toss ι} {Y : Survey (Port p N M)}

namespace Atlas
variable {F : Atlas ι p N M H} {A : Point → Prop}

variable {ℓ : Layout H} {G : ℕ → Point → Prop} {U : Finset Point}

variable {C : ℕ}

open Cylinder

namespace Stack
variable {B₀ B₁ : Stack ι (Fin m) p N M H} {e : Perm (Port p N M)}
  {A₀ : Fin m → Point → Prop} {ε δ : ℝ} {V : Finset Node} {j : Fin m}


variable [Fintype ι] [NeZero m] {Q : Finset (Port p N M)}
  {D : ℕ}

theorem intact_inherit {A A' : Node → Prop} {u : Node}
    (hu : ∀ v : Node, parent (b^k) v.2 = u.2 → A v → A' v)
    (ha : intact b A k u) : intact b A' k u := by
  induction k generalizing u with
  | zero => exact intact_zero.mpr (hu u (by simp) (intact_zero.mp ha))
  | succ k ih =>
    have hx (a : Digit b) : intact b A k (below b u a) → intact b A' k (below b u a) := by
      refine ih fun v hv => hu v ?_
      rw [pow_succ,parent_mul,hv]
      exact parent_child _ _
    rw [intact] at ha ⊢
    rintro ⟨v,w,hn,hv,hw⟩
    exact ha ⟨v,w,hn,fun he => hv (hx v he),fun he => hw (hx w he)⟩

omit [Fintype ι] [NeZero m] in
theorem pass_inherit (hh : ∀ z ∈ B₀.testBox ℓ Z,
    Live (B₀.machine.run c) Q z → Live (B₀.machine.run c) T z)
    (ho : intact ℓ.b (Cylinder.pad (B₀.FailureTest ℓ A₀ Q c)) ℓ.n (0,Z)) :
    intact ℓ.b (Cylinder.pad (B₀.FailureTest ℓ A₀ T c)) ℓ.n (0,Z) := by
  refine intact_inherit ?_ ho
  intro u hu hf j hj hA i hi
  have hr := hf j hj hA i hi
  refine ⟨hr.sound,?_,hr.test⟩
  intro x
  refine le_trans (card_le_card ?_) (hr.sparse x)
  intro y hy
  obtain ⟨hy,hd,he⟩ := mem_filter.mp hy
  have hv : parent H y ∈ tiles (ℓ.b^ℓ.n) Z := by
    rw [mem_tiles (pow_pos ℓ.base_pos _),he]
    exact hu
  exact mem_filter.mpr ⟨hy,fun h => hd (hh _ (testBox_in B₀ j i hv) h),he⟩

def regular (B₀ : Stack ι (Fin m) p N M H) (ℓ : Layout H) (A₀ : Fin m → Point → Prop)
    (D : ℕ) (c : Toss ι) :=
  ∀ T, Brief (B₀.machine.run c) T D →
    canopy ℓ.b ℓ.d ℓ.n ℓ.o (Cylinder.pad (B₀.FailureTest ℓ A₀ T c))

def roofLoss (ℓ : Layout H) (ε : ℝ) :=
  (((ℓ.b^(ℓ.d-ℓ.n))^3:ℕ):ℝ) * upperLoss ℓ.b ℓ.d ℓ.n 1 (ε^3)

theorem Duplex.roof (h : Duplex B₀ B₁ e ℓ A₀ C S ε P) (hs : B₀.Different ℓ A₀)
    (ht : m ≤ ℓ.b^ℓ.n) (hc : canopy ℓ.b ℓ.d ℓ.n ℓ.o (Cylinder.pad A₀))
    (hd : roomy ℓ m M D) :
    (fair ι).law.event (fun c => ¬B₀.regular ℓ A₀ D c) ≤ roofLoss ℓ ε := by
  let V := tiles (ℓ.b^(ℓ.d-ℓ.n)) ℓ.o
  let bad := fun X c => ¬canopy ℓ.b ℓ.d ℓ.n ℓ.o
    (Cylinder.pad (B₀.FailureTest ℓ A₀ (orbitStation B₀ B₁ e ℓ A₀ X) c))
  have hi (c) (_ : c ∈ (fair ι).law.dom) (hn : ¬B₀.regular ℓ A₀ D c) :
      ∃ X ∈ V, bad X c := by
    by_contra! hu
    apply hn
    intro T hT Z hZ
    obtain ⟨X,hX,hx⟩ := h.clear_station ht hc hd hT Z
    exact pass_inherit hx ((of_not_not (hu X hX)) Z hZ)
  refine ((fair ι).law.event_union V bad hi).trans ?_
  have hp (X) (hx : X ∈ V) : (fair ι).law.event (bad X) ≤ upperLoss ℓ.b ℓ.d ℓ.n 1 (ε^3) :=
    (h.station_rare (h.any_station ht hc hx) hs).roof _ _
  refine (sum_le_sum hp).trans_eq ?_
  rw [sum_const,nsmul_eq_mul,roofLoss,show V.card = _ from tiles_card _ _]

end Stack
end Atlas
end Mott
