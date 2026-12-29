module

public import Sweep.Duplex

/-! # Space and cyclic time before identification of the two ends -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott.Cylinder
set_option synthInstance.maxSize 512

open BoxGrid
abbrev Node := ℕ × Point
abbrev Digit (b : ℕ) := Fin b × Site b

variable {Ω κ : Type} {b c d k n r R H a m : ℕ}
  {x y z X Y Z : Node} {U V W : Finset Node}
  {P : Weighted Ω} {D θ ε : ℝ} {test : Ω → Node → Prop}


def up (b : ℕ) (x : Node) : Node := (x.1 / b, parent b x.2)
def below (b : ℕ) (x : Node) (u : Digit b) : Node := (x.1*b+u.1.val, child b x.2 u.2)
def part (hb : 0 < b) (x : Node) : Digit b := (⟨x.1 % b,Nat.mod_lt _ hb⟩,digit hb x.2)

theorem up_below (x : Node) (u : Digit b) : up b (below b x u) = x := by
  have hp := u.1.isLt
  apply Prod.ext
  · simp only [up,below,Nat.mul_comm x.1,Nat.mul_add_div (show 0 < b by omega),
      Nat.div_eq_of_lt hp,add_zero]
  exact parent_child _ _

theorem below_up (hb : 0 < b) (x : Node) : below b (up b x) (part hb x) = x := by
  apply Prod.ext
  · exact Nat.div_add_mod' x.1 b
  exact child_parent hb _

theorem below_inj (b : ℕ) (x : Node) : Function.Injective (below b x) := by
  intro u v h
  exact Prod.ext (Fin.ext (Nat.add_left_cancel (congrArg Prod.fst h))) (child_inj _ _ (congrArg Prod.snd h))

theorem up_mul (b c : ℕ) (x : Node) : up (b*c) x = up c (up b x) := by
  apply Prod.ext
  · exact (Nat.div_div_eq_div_mul _ _ _).symm
  exact parent_mul _ _ _

@[simp] theorem up_one (x : Node) : up 1 x = x := by simp [up]

def column (U : Finset Node) (i : ℕ) := (U.filter (fun x => x.1 = i)).image Prod.snd

@[simp] theorem mem_column {x : Point} {i : ℕ} : x ∈ column U i ↔ (i,x) ∈ U := by
  constructor
  · intro hx
    obtain ⟨⟨j,y⟩,hy,rfl⟩ := mem_image.mp hx
    obtain ⟨hY,he⟩ := mem_filter.mp hy
    change j = i at he
    subst i
    exact hY
  exact fun hx => mem_image.mpr ⟨(i,x),mem_filter.mpr ⟨hx,rfl⟩,rfl⟩

theorem column_size (U : Finset Node) (i : ℕ) :
    (column U i).card = (U.filter (fun x => x.1 = i)).card :=
  card_image_of_injOn fun _ hx _ hy he =>
    Prod.ext ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) he

theorem count_columns (h : ∀ x ∈ U, x.1 < m) :
    ∑ i : Fin m, (column U i.val).card = U.card := by
  have ht := sum_fiberwise_of_maps_to (s := U) (t := range m)
    (fun x hx => mem_range.mpr (h x hx)) (fun _ => (1:ℕ))
  rw [← Finset.sum_range (fun i => (column U i).card)]
  simpa only [column_size,sum_const,smul_eq_mul,mul_one] using ht

structure Scatter (b n r : ℕ) (U : Finset Node) : Prop where
  thin : ∀ i, Spread b n r (column U i)

theorem Scatter.mono (h : Scatter b n r U) (hv : V ⊆ U) : Scatter b n r V :=
  ⟨fun i => (h.thin i).mono (fun _ hx => mem_column.mpr (hv (mem_column.mp hx)))⟩

theorem scatter_card (n b : ℕ) (h : U.card ≤ r) : Scatter b n r U :=
  ⟨fun i => spread_card ((column_size U i).trans_le ((card_filter_le _ _).trans h))⟩

def portion (b : ℕ) (U : Finset Node) (X : Node) := U.filter fun y => up b y = X

theorem Scatter.lower (h : Scatter b n r U)
    (hv : ∀ y ∈ V, up b y ∈ U)
    (hc : ∀ x ∈ U, (portion b V x).card ≤ 2) :
    Scatter b (n+1) r V := by
  refine ⟨fun i => (h.thin (i/b)).lower (fun y hy => mem_column.mpr (hv _ (mem_column.mp hy))) ?_⟩
  intro x hx
  apply le_trans _ (hc _ (mem_column.mp hx))
  exact card_le_card_of_injOn (Prod.mk i) (fun y hy => mem_filter.mpr
    ⟨mem_column.mp (mem_filter.mp hy).1,Prod.ext rfl (mem_filter.mp hy).2⟩)
    (fun _ _ _ _ he => congrArg Prod.snd he)

end Mott.Cylinder
