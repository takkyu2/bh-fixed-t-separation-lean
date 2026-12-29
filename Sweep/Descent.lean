module

public import Sweep.CylinderLayer

/-! # Finding a well surrounded cell along a long passage -/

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


theorem obstruction (hh : 0 < H) (hb : 0 < b)
    (hy : SafeAt m (H*b) (16*(H*b)) (G (k+1)) y)
    (hz : Within m R y z) (hr : R+16*H ≤ H*b) (hn : ¬SafeAt m H (16*H) (G k) z) :
    ∃ w, Within m (16*H) z w ∧ up b (up H w) ∈ nearby m (H*b) y ∧
      G (k+1) (up b (up H w)) ∧ ¬ G k (up H w) := by
  obtain ⟨w,hw⟩ := not_forall.mp hn
  obtain ⟨hw,he⟩ := not_imp.mp hw
  have hv := (hz.trans hw).mono hr
  refine ⟨w,hw,?_⟩
  rw [← up_mul]
  exact ⟨hv.nearby (by positivity),hy w (hv.mono (by omega)),he⟩

theorem Layers.descend (hg : Layers b d G) (hk : k < d)
    (hh : 0 < H) (hb : 32768 ≤ b)
    (h : Walk m A x y) (hn : ¬Within m (16*(H*b)) x y)
    (hy : SafeAt m (H*b) (16*(H*b)) (G (k+1)) y) :
    ∃ z, Walk m A x z ∧ Within m (19480*H) y z ∧ SafeAt m H (16*H) (G k) z := by
  have ht : 32768*H ≤ H*b := by rw [mul_comm]; exact Nat.mul_le_mul_left _ hb
  have hs (i : Fin 487) : 40*H*i.val+1 ≤ 19480*H := by
    have := Nat.mul_le_mul_left (40*H) (show i.val ≤ 486 by omega)
    omega
  have ha (i : Fin 487) := h.into (R := 40*H*i.val)
    (fun he => hn (he.mono (by have := hs i; omega)))
  choose f hf hq using ha
  have hc (i : Fin 487) := (hq i).1.mono (hs i)
  by_contra! hd
  have hw (i : Fin 487) := obstruction (b := b) (k := k) (G := G) hh (by omega) hy
    (hc i) (by omega) (hd (f i) (hf i) (hc i))
  choose w hw' he using hw
  let g : Fin 487 → Node := fun i => up H (w i)
  have hinj : Function.Injective g := by
    intro i j hij
    by_contra hn'
    have hv := up_close hh (hw' i).right (hw' j).right hij
    exact (hq i).gap (hq j) (fun h => hn' (Fin.ext h)) (by omega : 16*H+H+16*H < 40*H)
      (((hw' i).trans hv).trans (hw' j).symm)
  exact (by decide : ¬487 ≤ 486) (hg.few hk hinj he)

theorem Layers.visit (hg : Layers b d G) (hb : 32768 ≤ b)
    (hA : ∀ u, A u → SafeAt m 1 15 (G 0) u → ∃ v, Near 12 u.2 v.2 ∧ Q v)
    (hk : k ≤ d) (h : Walk m A x y) (hn : ¬Within m (16*b^k) x y)
    (hy : SafeAt m (b^k) (16*b^k) (G k) y) :
    ∃ v, Near (13*b^k) y.2 v.2 ∧ Q v := by
  induction k generalizing y with
  | zero =>
    simp only [pow_zero,mul_one] at hy hn ⊢
    obtain ⟨u,hu,ha⟩ := h.before (by rintro rfl; exact hn (Within.refl _ h.left))
    obtain ⟨v,hv,hq⟩ := hA u ha (hy.shift hu (by decide : 1 + 15 ≤ 16))
    exact ⟨v,hu.space.trans hv,hq⟩
  | succ k ih =>
    rw [pow_succ] at hy hn ⊢
    have hp : 0 < b := by omega
    have ht : 32768*b^k ≤ b^k*b := by rw [Nat.mul_comm 32768]; exact Nat.mul_le_mul_left _ hb
    obtain ⟨u,hu,he,hg'⟩ := hg.descend hk (by positivity) hb h hn hy
    obtain ⟨v,hv,hq⟩ := ih (by omega) hu
      (fun hz => hn ((hz.trans he.symm).mono (by omega))) hg'
    exact ⟨v,(he.space.trans hv).mono (by omega),hq⟩

end Mott.Cylinder
