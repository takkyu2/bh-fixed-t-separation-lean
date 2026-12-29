module

public import Sweep.Cylinder

/-! # Binary witnesses on four-dimensional cells -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott.Cylinder
set_option synthInstance.maxSize 512

open BoxGrid
variable {Ω κ : Type} {b c d k n r R H a m : ℕ}
  {x y z X Y Z : Node} {U V W : Finset Node}
  {P : Weighted Ω} {D θ ε : ℝ} {test : Ω → Node → Prop}

abbrev Fork (b : ℕ) (U : Finset Node) := ↥U → Digit b × Digit b

def pairOf (g : Fork b U) (u : ↥U) : Finset Node :=
  {below b u.val (g u).1, below b u.val (g u).2}

def branch (g : Fork b U) := univ.biUnion (pairOf g)

def proper (g : Fork b U) := ∀ u, (g u).1 ≠ (g u).2

theorem fork_count (b : ℕ) (U : Finset Node) :
    Fintype.card (Fork b U) = (b^8)^U.card := by
  rw [Fintype.card_fun,Fintype.card_coe,Fintype.card_prod,show Fintype.card (Digit b) = b^4 by
    unfold Digit
    rw [Fintype.card_prod,Fintype.card_fin,site_card,pow_succ' b 3],← pow_add]

variable {g : Fork b U}

theorem pair_parent {z : Node} {u : ↥U} (h : z ∈ pairOf g u) :
    up b z = u.val := by
  simp only [pairOf,mem_insert,mem_singleton] at h
  rcases h with rfl|rfl <;> exact up_below _ _

theorem branch_parent {z : Node} (h : z ∈ branch g) :
    up b z ∈ U := by
  obtain ⟨u,_,hu⟩ := mem_biUnion.mp h
  rw [pair_parent hu]; exact u.property

theorem branch_fiber (g : Fork b U) (x) (hx : x ∈ U) :
    (portion b (branch g) x).card ≤ 2 := by
  have hs : portion b (branch g) x ⊆ pairOf g ⟨x,hx⟩ := by
    intro y hy
    obtain ⟨hy,he⟩ := mem_filter.mp hy
    obtain ⟨u,_,hu⟩ := mem_biUnion.mp hy
    have he' : (⟨x,hx⟩ : ↥U) = u := Subtype.ext (he.symm.trans (pair_parent hu))
    rwa [he']
  exact (card_le_card hs).trans (card_le_two)

theorem branch_card (h : proper g) : (branch g).card = U.card*2 := by
  have hs : (Set.univ : Set (↥U)).PairwiseDisjoint (pairOf g) := by
    intro u _ v _ huv
    exact disjoint_left.mpr fun _ hu hv =>
      huv (Subtype.ext ((pair_parent hu).symm.trans (pair_parent hv)))
  rw [branch,card_biUnion (by simpa using hs)]
  have he (u) : (pairOf g u).card = 2 := card_pair
    (fun h' => h u (below_inj _ _ h'))
  simp only [he,sum_const,smul_eq_mul,card_univ,Fintype.card_coe]

theorem Scatter.branch (h : Scatter b n r U) (g : Fork b U) :
    Scatter b (n+1) r (Cylinder.branch g) :=
  h.lower (fun _ => branch_parent) (branch_fiber _)

def double (b : ℕ) (A : Node → Prop) (X : Node) :=
  ∃ u v : Digit b, u ≠ v ∧ A (below b X u) ∧ A (below b X v)

theorem all_double {A : Node → Prop} (h : ∀ X ∈ U, double b A X) :
    ∃ g : Fork b U, proper g ∧ ∀ y ∈ branch g, A y := by
  choose u v hu hv hw using fun x : ↥U => h x.val x.property
  let g : Fork b U := fun x => (u x,v x)
  refine ⟨g,hu,?_⟩
  intro y hy
  obtain ⟨x,_,hx⟩ := mem_biUnion.mp hy
  simp only [pairOf,mem_insert,mem_singleton] at hx
  rcases hx with rfl|rfl
  · exact hv x
  exact hw x

noncomputable def intact (b : ℕ) (A : Node → Prop) : ℕ → Node → Prop
  | 0 => A
  | k+1 => fun X => ¬double b (fun y => ¬intact b A k y) X

variable {A : Node → Prop}

@[simp] theorem intact_zero : intact b A 0 X ↔ A X := by rw [intact]

theorem broken : ¬intact b A (k+1) X ↔ double b (fun y => ¬intact b A k y) X := by
  rw [intact,not_not]


end Mott.Cylinder
