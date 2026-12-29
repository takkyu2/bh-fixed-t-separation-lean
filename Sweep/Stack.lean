module

public import Sweep.PartRows

/-! # Disjoint strips on a common switch circuit -/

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



variable {κ : Type} {j : κ} {D : Switches ι (Port p N M)}
  {A₀ : κ → Point → Prop} {ε δ q : ℝ}


structure Stack (ι κ : Type) [DecidableEq ι] (p N M H : ℕ) where
  machine : Switches ι (Port p N M)
  clock : Clocked machine
  tag : Fin p → κ
  name : κ → Point → Fin p
  home : κ → Fin p → Point
  time : κ → Point → Stamp N M → Chime (3*H)
  pick : κ → Point → Picker ι (Stamp N M)
  assign : ∀ j x, tag (name j x) = j

namespace Stack
variable (B₀ : Stack ι κ p N M H)

def atlas (j : κ) : Atlas ι p N M H :=
  ⟨B₀.machine,B₀.clock,B₀.name j,B₀.home j,B₀.time j,B₀.pick j⟩

def take (T : Finset (Port p N M)) (j : κ) := T.filter fun z => B₀.tag z.2 = j

theorem component (hz : z ∈ T) : z ∈ B₀.take T (B₀.tag z.2) :=
  mem_filter.mpr ⟨hz,rfl⟩

theorem underlying (j : κ) : B₀.take T j ⊆ T := filter_subset _ _

theorem combine [Fintype κ] (w : Port p N M → ℝ) (V : Finset (Port p N M)) :
    ∑ j, ∑ z ∈ B₀.take V j, w z = ∑ z ∈ V, w z :=
  sum_fiberwise_of_maps_to (s := V) (t := (univ : Finset κ))
    (fun a _ => mem_univ (B₀.tag a.2)) w

def survey (ℓ : Layout H) (C S : ℕ) (T : Finset (Port p N M)) : Survey (Port p N M) :=
  ⟨T,N,C,fun z => ((B₀.atlas (B₀.tag z.2)).search ℓ.B C S T).want z⟩

theorem length (hz : z ∈ B₀.take T j) (g : Perm (Port p N M)) :
    (B₀.survey ℓ C S T).length g z =
      ((B₀.atlas j).search ℓ.B C S (B₀.take T j)).length g z := by
  simp only [Survey.length,Survey.stops,survey,(mem_filter.mp hz).2]; rfl

def Trials (ℓ : Layout H) (A₀ : κ → Point → Prop) (T : Finset (Port p N M)) :=
  ∀ j, (B₀.atlas j).Trial ℓ (A₀ j) (B₀.take T j)

variable {B₀}

theorem Trials.sub (ht : B₀.Trials ℓ A₀ T) (hv : P ⊆ T) : B₀.Trials ℓ A₀ P :=
  fun j => (ht j).sub (filter_subset_filter _ hv)

theorem Trials.cuts (ht : B₀.Trials ℓ A₀ T) : OnCuts T :=
  fun _ hz => (ht _).oncuts _ (B₀.component hz)

theorem Trials.late (hl : Late C S T) (j : κ) : Late C S (B₀.take T j) :=
  fun z hz => hl z (B₀.underlying _ hz)

variable (ht : B₀.Trials ℓ A₀ T) (ha : ∀ j X, A₀ j X → (B₀.atlas j).OpenSound ℓ.B X)
  (hl : Late C S T) (hr : RangeOK ℓ C S M)

include ht ha hl hr

theorem Trials.covered (hz : z ∈ B₀.take T j)
    (hn : n ≤ (B₀.survey ℓ C S T).length (B₀.machine.run c) z) :
    B₀.tag (back (B₀.machine.run c) z n).2 = j := by
  have hh := ha j _ ((ht j).use z hz)
  obtain ⟨u,hu,_,he⟩ := hh.center ((ht j).listed _ hz) rfl ℓ.width
  have hv : n ≤ C*(N+1) := hn.trans (Nat.mul_le_mul_right _
    ((B₀.survey ℓ C S T).bound (B₀.machine.run c) z))
  have hi : C ≤ z.1.1.val := by have := hl z (B₀.underlying _ hz); omega
  obtain ⟨v,hv',_⟩ := hh.view.locate hi hh.speed
    (hu.mono (by have := hr.initial; have := ℓ.speed; omega)) (back (B₀.machine.run c) z) he
      (fun l => ⟨c,apply_back _ _ _⟩) hv
  rw [hv']
  exact B₀.assign _ _

theorem Trials.restrict (j : κ) :
    (B₀.atlas j).Restrict (B₀.survey ℓ C S T)
      ((B₀.atlas j).search ℓ.B C S (B₀.take T j)) := by
  refine ⟨rfl,rfl,ht.cuts,fun i x hx => mem_filter.mpr ⟨hx,B₀.assign _ _⟩,?_⟩
  rintro c i x ⟨z,hz,n,hn,hm,he⟩
  have hh := ht.covered ha hl hr (B₀.component hz) (c := c) hm
  change back (B₀.machine.run c) z n = _ at he
  rw [he,show B₀.tag ((B₀.atlas j).mark i x).2 = j from B₀.assign _ _] at hh
  have hz' : z ∈ B₀.take T j := mem_filter.mpr ⟨hz,hh.symm⟩
  exact ⟨z,hz',n,hn,(B₀.length hz' _ ▸ hm),he⟩

end Stack
end Atlas
end Mott
