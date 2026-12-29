module

public import Sweep.SeamLight
public import Mott.Radial

/-! # Counting separated hot rows once across the full time cylinder -/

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


variable [Fintype ι] (I : Current (pulse z₀) B₀.machine P c)


variable {r : ℕ}

theorem hot_sum (hz : z₀.1.2 = 0)
    (hg : ∀ j, (B₀.atlas j).OpenGround ℓ (pulse z₀) P c (B₀.localTree ℓ A₀ P c j))
    (hb : Bands ℓ k r) (hp : 0 < h)
    {a : Fin r → Node} (ha : ∀ i, hot ℓ A₀ I h (a i))
    (hs : ∀ i j, i ≠ j → ¬ Near (ℓ.b^k) (a i).2 (a j).2) :
    r * h^2 ≤ ℓ.cost * 2 := by
  choose tag _ ht using ha
  let g : Fin r → Point := fun i => (a i).2
  have hl : ℓ.light 1 univ g := by
    have h₁ : ∀ i j, i ≠ j → ¬Near (1*ℓ.b^k) (g i) (g j) := by simpa [g]
    have h₂ := spaced_sparse (d := ℓ.d) (by decide : 0 < 1) ℓ.base_pos ℓ.growth hb.rate h₁
    rwa [show parent 1 ∘ g = g from funext fun i => parent_one _] at h₂
  let U (j : Fin m) := univ.filter fun i => tag i = j
  have hu (j : Fin m) : (U j).card ≤ ℓ.capacity :=
    (card_filter_le _ _).trans (by simpa using hb.size)
  have hj (j : Fin m) : (∑ i ∈ U j, h^2) ≤ ℓ.cost * ∑ i, partDebit I B₀.tag j i := by
    have hr : (B₀.atlas j).Restrict (pulse z₀) (pulse z₀) :=
      ⟨rfl,rfl,pulse_cut hz,fun _ _ h => h,fun _ _ _ h => h⟩
    have hc : ((U j).card:ℝ) ≤ 1 * ℓ.capacity := by simpa using hu j
    have hd := restrict_high (F := B₀.atlas j) (w := fun _ => h) (f := g)
      (tag := B₀.tag) (j := j) (S := 1) rfl I (hg j) hr (B₀.assign j)
      zero_le_one (Sparse.mono hl (filter_subset _ _ : U j ⊆ univ)) hc (fun _ _ => hp.le)
    simp only [Nat.cast_one,one_mul,mul_one] at hd
    apply hd
    intro J hJ i hi
    change Current (pulse z₀) B₀.machine P c at J
    obtain rfl := eq_of_heq hJ
    rw [← (mem_filter.mp hi).2]
    exact ht i
  have he := sum_le_sum (s := univ) fun j _ => hj j
  have hv : ∑ j, ∑ _i ∈ U j, h^2 = ∑ _i : Fin r, h^2 :=
    sum_fiberwise_of_maps_to (s := univ) (t := (univ : Finset (Fin m)))
      (fun i _ => mem_univ (tag i)) (fun _ => h^2)
  rw [hv,← mul_sum] at he
  have hd := part_sum (F := B₀.atlas (B₀.tag z₀.2)) I B₀.tag
  simpa [pulse] using he.trans (mul_le_mul_of_nonneg_left hd ℓ.nonneg)

end Stack
end Atlas
end Mott
