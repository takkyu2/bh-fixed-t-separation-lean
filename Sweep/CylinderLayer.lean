module

public import Sweep.CylinderWalk

/-! # Two missing children per four-dimensional parent -/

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


variable {A Q : Node → Prop} {G : ℕ → Node → Prop}


def chain (b d : ℕ) (o : Point) (A : Node → Prop) (k : ℕ) (X : Node) :=
  X.2 ∈ tiles (b^(d-k)) o ∧ ∀ j ≤ d-k, intact b A (k+j) (up (b^j) X)

def joined (b d : ℕ) (o : Point) (A A' : Node → Prop) (k : ℕ) (X : Node) :=
  chain b d o A k X ∧ chain b d o A' k X

def Layers (b d : ℕ) (G : ℕ → Node → Prop) : Prop :=
  ∀ k < d, ∀ X, G (k+1) X →
    ∀ V : Finset Node, (∀ y ∈ V, up b y = X ∧ ¬ G k y) → V.card ≤ 2

variable {o : Point} {A' : Node → Prop}

theorem chain.now (h : chain b d o A k X) : intact b A k X :=
  by simpa using h.2 0 (Nat.zero_le _)

theorem chain.down (h : chain b d o A (k+1) X) (hb : 0 < b)
    (hk : k < d) (he : up b y = X) (hy : intact b A k y) : chain b d o A k y := by
  constructor
  · rw [mem_tiles (by positivity),show d-k = d-(k+1)+1 by omega,pow_succ',parent_mul,
      show parent b y.2 = X.2 from congrArg Prod.snd he]
    exact (mem_tiles (by positivity)).mp h.1
  intro j hj
  cases j with
  | zero => simpa
  | succ j =>
    rw [pow_succ',up_mul,he,show k+(j+1) = k+1+j by omega]
    exact h.2 _ (by omega)

theorem chain.single (h : chain b d o A (k+1) X) (hb : 0 < b) (hk : k < d)
    (hv : ∀ y ∈ V, up b y = X) :
    (V.filter fun y => ¬chain b d o A k y).card ≤ 1 := by
  have hh (y) (hy : y ∈ V) : below b X (part hb y) = y := by rw [← hv y hy,below_up]
  apply card_le_one.mpr
  intro u hu v hw
  obtain ⟨hu,hn⟩ := mem_filter.mp hu
  obtain ⟨hw,hm⟩ := mem_filter.mp hw
  by_contra he
  apply (not_not.mpr h.now)
  apply broken.mpr
  refine ⟨part hb u,part hb v,fun e => he ((hh u hu).symm.trans
    ((congrArg (below b X) e).trans (hh v hw))),?_,?_⟩
  · rw [hh u hu]; exact fun h' => hn (h.down hb hk (hv _ hu) h')
  rw [hh v hw]; exact fun h' => hm (h.down hb hk (hv _ hw) h')

theorem layers_joined (hb : 0 < b) (d : ℕ) (o : Point) (A A' : Node → Prop) :
    Layers b d (joined b d o A A') := by
  intro k hk X h V hv
  have h₀ := fun y hy => (hv y hy).1
  refine le_trans (card_le_card ?_) ((card_union_le _ _).trans (Nat.add_le_add
    (h.1.single hb hk h₀) (h.2.single hb hk h₀)))
  intro y hy
  rcases not_and_or.mp (hv _ hy).2 with h|h
  · exact mem_union_left _ (mem_filter.mpr ⟨hy,h⟩)
  exact mem_union_right _ (mem_filter.mpr ⟨hy,h⟩)

theorem Layers.few (hl : Layers b d G) (hk : k < d) {f : Fin n → Node}
    (hf : Function.Injective f)
    (he : ∀ i, up b (f i) ∈ nearby m a x ∧ G (k+1) (up b (f i)) ∧ ¬G k (f i)) :
    n ≤ 486 := by
  let g := up b ∘ f
  let T := (nearby m a x).filter (G (k+1))
  have hT : T.card ≤ 243 := (card_filter_le _ _).trans (nearby_card _ _ _)
  have ht : ∀ i ∈ univ, g i ∈ T := fun i _ => mem_filter.mpr ⟨(he i).1,(he i).2.1⟩
  rw [← Fintype.card_fin n,← card_univ]
  refine (count_by (k := 2) ht ?_).trans (Nat.mul_le_mul_right _ hT)
  intro y hy
  rw [← card_image_of_injective _ hf]
  refine hl k hk y (mem_filter.mp hy).2 _ ?_
  intro z hz
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
  exact ⟨(mem_filter.mp hi).2,(he i).2.2⟩

end Mott.Cylinder
