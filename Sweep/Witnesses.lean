module

public import Sweep.CylinderColor

/-! # Enumerating simultaneous dark witnesses over disjoint strips -/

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


theorem mem_take {κ : Type} {D : Stack ι κ p N M H} {l : κ} :
    z ∈ D.take T l ↔ z ∈ T ∧ D.tag z.2 = l := mem_filter

abbrev Selections (m M H B K : ℕ) (V : Finset Node) :=
  (j : Fin m) → Entries M H B K (Cylinder.column V j.val)

theorem selections_card (h : spanTime m V) :
    Fintype.card (Selections m M H B K V) ≤ (options M H B K)^V.card := by
  unfold Selections
  rw [Fintype.card_pi]
  refine le_trans (prod_le_prod₀ (fun _ _ => Nat.zero_le _) (fun j _ => entries_size M H B K (Cylinder.column V j.val))) ?_
  rw [prod_pow_eq_pow_sum,count_columns h]

def witness (B₀ : Stack ι (Fin m) p N M H) (g : Selections m M H B K V) :=
  univ.biUnion fun j => (B₀.atlas j).subjects (g j)

variable (g : Selections m M H B K V)

theorem tagged (hz : z ∈ (B₀.atlas j).subjects (g j)) : B₀.tag z.2 = j := by
  obtain ⟨u,_,hu⟩ := mem_biUnion.mp hz
  obtain ⟨x,_,rfl⟩ := mem_image.mp hu
  exact B₀.assign _ _

theorem witness_part (B₀ : Stack ι (Fin m) p N M H) (j : Fin m) :
    B₀.take (B₀.witness g) j = (B₀.atlas j).subjects (g j) := by
  ext z
  constructor
  · intro hz
    obtain ⟨hz,hz'⟩ := mem_take.mp hz
    obtain ⟨w,_,hw⟩ := mem_biUnion.mp hz
    rwa [hz'.symm,tagged g hw]
  intro hz
  exact mem_take.mpr ⟨mem_biUnion.mpr ⟨j,mem_univ _,hz⟩,tagged g hz⟩

theorem witness_card (h : spanTime m V)
    (ha : ∀ j : Fin m, ∀ X ∈ Cylinder.column V j.val, (B₀.atlas j).OpenSound B X) :
    (B₀.witness g).card = V.card*K := by
  have hd : (↑(univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint
      (fun j => (B₀.atlas j).subjects (g j)) := by
    intro i _ j _ hn
    exact disjoint_left.mpr fun v hv hw => hn ((tagged g hv).symm.trans (tagged g hw))
  rw [witness,card_biUnion hd]
  simp only [fun j => open_subjects_card (g j) (ha j),← sum_mul,count_columns h]

theorem witness_of_absent
    (h : absent (fun c => pad (fun j => (B₀.atlas j).open_darkTest ℓ (ℓ.useful (A₀ j)) P c)) V c) :
    ∃ f : Selections m M H ℓ.B ℓ.K V, InStrip (B₀.witness f) ∧
      ∀ z ∈ B₀.witness f, ¬ Live (B₀.machine.run c) P z := by
  have hh (j : Fin m) : misses ((B₀.atlas j).open_darkTest ℓ (ℓ.useful (A₀ j)) P)
      (Cylinder.column V j.val) c :=
    fun x hx he => h _ (Cylinder.mem_column.mp hx) (pad_at.mpr he)
  choose f hf using fun j => open_entries_witness (hh j)
  refine ⟨f,?_,?_⟩
  · intro z hz
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp hz
    exact (hf j).1 _ hj
  intro z hz
  obtain ⟨j,_,hj⟩ := mem_biUnion.mp hz
  exact (hf j).2 _ hj

end Stack
end Atlas
end Mott
