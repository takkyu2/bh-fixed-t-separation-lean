module

public import Sweep.Escape

/-! # Every clear strip supplies an absorbing spatial comparison -/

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



variable {z₀ : Port p N M}

theorem open_pulse (F : Atlas ι p N M H) (ℓ : Layout H) (hz : z.1.2 = 0) :
    F.OpenInspect ℓ.B ℓ.K (pulse z) := by
  have hs := ℓ.speed; have hh := ℓ.gap
  refine ⟨rfl,Nat.succ_pos _,by change 0*ℓ.B+3 ≤ H; omega,pulse_cut hz,
    fun hu => (Nat.lt_irrefl 0 hu).elim,?_⟩
  intro X
  exact (card_filter_le _ _).trans ((card_singleton _).trans_le ℓ.positive)

theorem open_pulse_ground (hh : 8 ≤ ℓ.σ^2) (ha : ℓ.occupied A)
    (hz : z.1.2 = 0) (hp : OnCuts P) (hP : F.largePins ℓ A ⊆ P) (he : z ∉ F.largePins ℓ A)
    (ht : topClear ℓ.b ℓ.d ℓ.n ℓ.o (F.strip_fitTest ℓ (ℓ.useful A) P c)) :
    F.OpenGround ℓ (pulse z) P c (F.strip_forest ℓ A P c) := by
  obtain ⟨Z,hZ,hc,hs,hf⟩ := ha.reselect ht
  have hv : F.pins Z ⊆ F.largePins ℓ A := pin_mono hs
  refine ⟨open_pulse F ℓ hz,?_,hp,ℓ.layer _ _,fun i hi _ h' => strip_forest_fit h' i hi,Z,
    ?_,hf,by omega,hv.trans hP,disjoint_singleton_left.mpr (fun h => he (hv h))⟩
  · change 0*ℓ.B+8*ℓ.B ≤ H
    have := ℓ.gap; omega
  simpa only [Layout.light,Nat.cast_one] using hZ.sparse (d := ℓ.d) hh

variable [Fintype ι] (I : Current Y F.machine P c)

theorem open_before (hp : OnCuts P) (hy : OnCuts Y.starts)
    (hs : F.OpenSound B X) (hh : B+3 ≤ H)
    (hx : x ∈ tiles H X) (hz : z.2 = F.name x) :
    ∃ y, Near B x y ∧ I.outflow z ≤ I.outflow (F.mark z.1.1 y) := by
  obtain ⟨u,hu,he⟩ := venue_at hx hs.pad
  have ha : I.path z 0 = (z.1,F.seats X u) := by
    rw [Current.path_zero,seats,Function.comp_apply,he]; exact Prod.ext rfl hz
  obtain ⟨v,hv,hd⟩ := hs.view.location (show z.1.2.val ≤ serial z.1 by
    rw [serial_val]; omega) (short_before (hs.speed z.1.1) z.1.2)
    (hu.mono hh) (I.path z) ha (fun l _ => (I.edge z l).1)
  have hh' := current_before I hp hy z
  rw [hv,prefix_rewind] at hh'
  exact ⟨venue H X v,by rw [← he]; exact Interior_near hu hd (by omega),hh'⟩


open Cylinder
namespace Stack
variable {B₀ B₁ : Stack ι (Fin m) p N M H} {e : Perm (Port p N M)}
  {A₀ : Fin m → Point → Prop} {ε : ℝ}

def fullTree (B₀ : Stack ι (Fin m) p N M H) (ℓ : Layout H)
    (A₀ : Fin m → Point → Prop) (P : Finset (Port p N M)) (c : Toss ι) :=
  joined ℓ.b ℓ.d ℓ.o (Cylinder.pad A₀) (Cylinder.pad (B₀.FailureTest ℓ A₀ P c))

def localTree (B₀ : Stack ι (Fin m) p N M H) (ℓ : Layout H)
    (A₀ : Fin m → Point → Prop) (P : Finset (Port p N M)) (c : Toss ι) (j : Fin m) :=
  (B₀.atlas j).strip_forest ℓ (A₀ j) P c

omit [Fintype ι] in
theorem tree_cover {j : Fin m} (h : B₀.fullTree ℓ A₀ P c 0 (j.val,X)) :
    B₀.localTree ℓ A₀ P c j 0 X :=
  useful_iff.mpr ⟨chain_zero ℓ.base_pos h.1,chain_zero ℓ.base_pos h.2⟩

omit [Fintype ι] in
theorem tree_base : Grounded ℓ A₀ (B₀.fullTree ℓ A₀ P c) :=
  fun _ _ h => (useful_iff.mp (tree_cover h)).1

theorem Guard.open (h : B₀.Guard ℓ A₀ C S ε P)
    (hi : m ≤ ℓ.b^k) (hk : k ≤ ℓ.n) (hz : z₀.1.2 = 0)
    (ha : ℓ.clear4 k n (Cylinder.pad A₀) x)
    (he : ∀ j, z₀ ∉ (B₀.atlas j).largePins ℓ (A₀ j))
    (ht : canopy ℓ.b ℓ.d ℓ.n ℓ.o (Cylinder.pad (B₀.FailureTest ℓ A₀ P c)))
    (j : Fin m) :
    (B₀.atlas j).OpenGround ℓ (pulse z₀) P c (B₀.localTree ℓ A₀ P c j) := by
  have hh := Layout.held.occupied (ha.slice hi j).center (hk.trans ℓ.height)
  exact open_pulse_ground h.costs.spatial hh hz h.cuts (h.fixed j) (he j)
    (ht.project ℓ.base_pos (hi.trans (Nat.pow_le_pow_right ℓ.base_pos hk)) j)

end Stack
end Atlas
end Mott
