module

public import Sweep.OrbitRows

/-! # Rarity of visible departures from a row mean along a separated sample -/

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

variable {G₀ : ℕ → Node → Prop} {D : Node → Prop} {o w : Node} {z₀ : Port p N M}
  {h : ℝ} {f : Port p N M → ℝ}


variable [Fintype ι] (I : Current (plain T) B₀.machine P c)
  {r : ℕ} {a₀ : Fin r → Node}

def tone (ℓ : Layout H) (A₀ : Fin m → Point → Prop)
    (I : Current (plain T) B₀.machine P c) (j : Fin m) (i : Fin (M+1)) :=
  (B₀.atlas j).center ℓ I (B₀.localTree ℓ A₀ P c j) i

def sees (B₀ : Stack ι (Fin m) p N M H) (ℓ : Layout H) (A₀ : Fin m → Point → Prop)
    (P : Finset (Port p N M)) (c : Toss ι) (j : Fin m) (i : Fin (M+1))
    (o : Node) (y : Point) :=
  i ≠ 0 ∧ Near 12 o.2 (parent H y) ∧
    (B₀.atlas j).sampleAt ℓ (plain ∅) P c (B₀.localTree ℓ A₀ P c j) i y

def flicker (ℓ : Layout H) (A₀ : Fin m → Point → Prop)
    (I : Current (plain T) B₀.machine P c) (δ : ℝ) (j : Fin m) (i : Fin (M+1)) (o : Node) :=
  ∃ y, B₀.sees ℓ A₀ P c j i o y ∧ δ < |(B₀.atlas j).value I i y - tone ℓ A₀ I j i|

omit [Fintype ι] in
theorem lamps_sparse (hg : 4^k*(r:ℝ) ≤ (ℓ.σ^k)^2)
    (hs : ∀ i j, i ≠ j → ¬Near (ℓ.b^(k+1)) (a₀ i).2 (a₀ j).2)
    {U : Finset (Fin r)} {q : Fin r → Point} (ht : ∀ i ∈ U, Near 12 (a₀ i).2 (q i)) :
    ℓ.light 1 U q := by
  let g := fun i => if i ∈ U then q i else (a₀ i).2
  have hv (i) : Near 12 (a₀ i).2 (g i) := by
    unfold g; split
    next hi => exact ht i hi
    exact Near.refl _ _
  have hx (i j) (hn : i ≠ j) : ¬Near (1*ℓ.b^k) (g i) (g j) := by
    intro h
    refine hs i j hn (((hv i).trans (h.trans (hv j).symm)).mono ?_)
    have hw := Nat.mul_le_mul_left (ℓ.b^k) (wide ℓ)
    have hp : 0 < ℓ.b^k := pow_pos ℓ.base_pos _
    rw [pow_succ]; omega
  have h₀ := spaced_sparse (d := ℓ.d) (by decide : 0 < 1) ℓ.base_pos ℓ.growth hg hx
  rw [show parent 1 ∘ g = g from funext fun _ => parent_one _] at h₀
  exact Sparse.congr (Sparse.mono h₀ (subset_univ U)) fun i hi => by simp [g,hi]

theorem flicker_bill (ht : T ⊆ P) (hp : OnCuts P)
    (hg : 4^k*(r:ℝ) ≤ (ℓ.σ^k)^2)
    (hs : ∀ i j, i ≠ j → ¬Near (ℓ.b^(k+1)) (a₀ i).2 (a₀ j).2)
    (hd : 0 ≤ δ) (j : Fin m) (i : Fin (M+1)) :
    ∑ u : Fin r, flag (flicker ℓ A₀ I δ j i (a₀ u)) * δ^2 ≤ ℓ.cost * (2 * P.card) := by
  let U := univ.filter fun u => flicker ℓ A₀ I δ j i (a₀ u)
  have he : ∑ u : Fin r, flag (flicker ℓ A₀ I δ j i (a₀ u)) * δ^2 =
      ∑ _u ∈ U, δ^2 := by simp only [U,flag,ite_mul,one_mul,zero_mul,sum_filter]
  rw [he]
  rcases eq_empty_or_nonempty U with he|⟨u,hu⟩
  · rw [he,sum_empty]; exact mul_nonneg ℓ.nonneg (by positivity)
  choose! q hq using fun u (hu : u ∈ U) => (mem_filter.mp hu).2
  have hw := lamps_sparse hg hs (U := U) (q := parent H ∘ q) (fun u hu => (hq u hu).1.2.1)
  have hv := centered_row (F := B₀.atlas j) (A := A₀ j) I ht hp (hq u hu).1.1 zero_le_one hw
    (fun u hu => ⟨(hq u hu).1.2.2.1,(hq u hu).1.2.2.2.1,
      (hq u hu).1.2.2.2.2.1,unlocked⟩)
  rw [mul_one] at hv
  exact (sum_le_sum fun u hu => by
    simpa only [tone,localTree,sq_abs] using pow_le_pow_left₀ hd (hq u hu).2.le 2).trans hv

end Stack
end Atlas
end Mott
