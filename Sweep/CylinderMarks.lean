module

public import Sweep.Descent

/-! # Counting separated lit tiles on an escaping trajectory -/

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


def reach (D n : ℕ) := 32*D*(n+1)

theorem Layers.marks (hg : Layers b d G) (hb : 32768 ≤ b)
    (hA : ∀ u, A u → SafeAt m 1 15 (G 0) u → ∃ v, Near 12 u.2 v.2 ∧ Q v)
    (hk : k ≤ d) (h : Walk m A x y)
    (hn : ¬Near (reach (b^k) n) x.2 y.2)
    (hx : ∀ z : Node, z.1 < m → Near (reach (b^k) n) x.2 z.2 → G k (up (b^k) z)) :
    ∃ f : Fin n → Node, (∀ i, Q (f i) ∧ (f i).2 ≠ x.2) ∧
      ∀ i j, i ≠ j → ¬Near (b^k) (f i).2 (f j).2 := by
  let D := b^k
  have hp : 0 < b := by omega
  have hd : 0 < D := pow_pos hp _
  have ht (i : Fin n) : 32*D*(i.val+1)+1+16*D ≤ reach D n := by
    have : 32*D*(i.val+1) ≤ 32*D*n := Nat.mul_le_mul_left (32*D) i.isLt
    rw [reach,Nat.mul_succ _ n]
    omega
  have hu (i : Fin n) := h.out (R := 32*D*(i.val+1))
    (fun he => hn (he.mono (by have := ht i; change _ ≤ reach D n; omega)))
  choose u hu he using hu
  have hv (i : Fin n) : ¬ Within m (16*D) x (u i) := by
    intro hn'
    apply (he i).2
    apply hn'.space.mono
    rw [Nat.mul_succ]
    omega
  have ha (i : Fin n) := hg.visit hb hA hk (hu i) (hv i)
    (fun z hz => hx z hz.right (((he i).1.trans hz.space).mono (ht i)))
  choose f hf hq using ha
  have hne (i : Fin n) : (f i).2 ≠ x.2 := by
    intro heq
    have ht := (hf i).symm
    rw [heq] at ht
    exact (he i).2 (ht.mono (by rw [Nat.mul_succ]; omega))
  refine ⟨f,fun i => ⟨hq i,hne i⟩,fun i j hij => ?_⟩
  exact (he i).separate (he j) (fun h => hij (Fin.ext (Nat.succ.inj h)))
    (by omega : 13*D+D+13*D < 32*D) (hf i) (hf j)

theorem distance_to_tile {x y : Point} (hh : 0 < H)
    (h : Near R (parent H x) (parent H y)) : Near ((R+1)*H) x y := by
  intro i
  have h₀ := h i
  have hx := parent_cell hh x i
  have hy := parent_cell hh y i
  have h₁ := Nat.mul_le_mul_right H h₀.1
  have h₂ := Nat.mul_le_mul_right H h₀.2
  simp only [Nat.add_mul,Nat.one_mul] at *
  omega

theorem cover_radius (hb : 0 < b) (hn : 8*(n+1) ≤ a) :
    (reach (b^k) n+1)*H ≤ span (H*b^k) a := by
  have h₁ := Nat.mul_le_mul_left (4*b^k) hn
  have h₂ : 32*b^k*(n+1) = 4*b^k*(8*(n+1)) := by ring
  have h₃ : 0 < b^k := by positivity
  rw [span,show 4*(H*b^k)*(a+1) = (4*b^k*a+4*b^k)*H by ring,reach]
  exact Nat.mul_le_mul_right H (by omega)

end Mott.Cylinder
