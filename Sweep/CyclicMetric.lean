module

public import Sweep.CylinderColor
public import Mott.Garland

/-! # The cyclic metric and the number of parents near one corner -/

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


structure Within (m R : ℕ) (x y : Node) : Prop where
  left : x.1 < m
  right : y.1 < m
  space : Near R x.2 y.2
  time : x.1 ≤ y.1+R ∧ y.1 ≤ x.1+R ∨ x.1+m ≤ y.1+R ∨ y.1+m ≤ x.1+R

theorem Within.refl (R : ℕ) (hx : x.1 < m) : Within m R x x :=
  ⟨hx,hx,Near.refl _ _,.inl ⟨by omega,by omega⟩⟩

theorem Within.symm (h : Within m R x y) : Within m R y x :=
  ⟨h.right,h.left,h.space.symm,by obtain ⟨_,_,_,h⟩ := h; omega⟩

theorem Within.mono (h : Within m R x y) (hr : R ≤ r) : Within m r x y :=
  ⟨h.left,h.right,h.space.mono hr,by obtain ⟨_,_,_,h⟩ := h; omega⟩

theorem Within.trans (h : Within m R x y) (h' : Within m r y z) : Within m (R+r) x z :=
  ⟨h.left,h'.right,h.space.trans h'.space,by
    obtain ⟨hx,hy,_,hh⟩ := h; obtain ⟨_,hz,_,ht⟩ := h'; omega⟩

theorem Within.eq (h : Within m 0 x y) : x = y := by
  refine Prod.ext ?_ h.space.eq
  obtain ⟨_,_,_,_⟩ := h; omega

theorem up_close (hb : 0 < b) (hx : x.1 < m) (hy : y.1 < m)
    (he : up b x = up b y) : Within m b x y := by
  refine ⟨hx,hy,same_block hb (congrArg Prod.snd he),.inl ?_⟩
  have ht : x.1 / b = y.1 / b := congrArg Prod.fst he
  have ha := Nat.div_add_mod' x.1 b
  have hd := Nat.div_add_mod' y.1 b
  have hc := Nat.mod_lt x.1 hb
  have hu := Nat.mod_lt y.1 hb
  rw [ht] at ha
  omega

def around (n : ℕ) := Icc (n-1) (n+1)

theorem around_card (n : ℕ) : (around n).card ≤ 3 := by
  rw [around,Nat.card_Icc]; omega

theorem around_div {u v : ℕ} (hb : 0 < b) (h₁ : u ≤ v+b) (h₂ : v ≤ u+b) :
    v/b ∈ around (u/b) := by
  have ht : u/b ≤ (v+b)/b := Nat.div_le_div_right h₁
  have hu : v/b ≤ (u+b)/b := Nat.div_le_div_right h₂
  rw [Nat.add_div_right _ hb] at ht hu
  exact mem_Icc.mpr ⟨Nat.sub_le_iff_le_add.mpr ht,hu⟩

def nearby (m b : ℕ) (x : Node) :=
  ((around (x.1/b) ∪ around 0 ∪ around ((m-1)/b)) ×ˢ ball 1 (parent b x.2))

theorem nearby_card (m b : ℕ) (x : Node) : (nearby m b x).card ≤ 243 := by
  rw [nearby,card_product]
  exact Nat.mul_le_mul ((card_union_le _ _).trans (Nat.add_le_add
    ((card_union_le _ _).trans (Nat.add_le_add (around_card _) (around_card _))) (around_card _)))
    (ball_card _ _)

theorem Within.nearby (h : Within m b x y) (hb : 0 < b) : up b y ∈ nearby m b x := by
  refine mem_product.mpr ⟨?_,mem_ball.mpr (close_box hb h.space le_rfl)⟩
  have hx := h.left; have hy := h.right
  rcases h.time with hh|hh|hh
  · exact mem_union_left _ (mem_union_left _ (around_div hb hh.1 hh.2))
  · exact mem_union_right _ (around_div hb (by omega) (by omega))
  have hu := around_div (u := 0) (v := y.1) hb (by omega) (by omega)
  rw [Nat.zero_div] at hu
  exact mem_union_left _ (mem_union_right _ hu)

end Mott.Cylinder
