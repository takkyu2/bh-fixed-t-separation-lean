module

public import Sweep.OrbitSight

/-! # A common good observation for the whole finite set of rows -/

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

structure Steady (ℓ : Layout H) (A₀ : Fin m → Point → Prop)
    (I : Current (plain T) B₀.machine P c) (δ : ℝ) (o : Node) : Prop where
  away : ∀ z ∈ P, ¬ Near 12 o.2 (B₀.region z)
  close : ∀ j i y, B₀.sees ℓ A₀ P c j i o y →
    |(B₀.atlas j).value I i y - tone ℓ A₀ I j i| ≤ δ

def budget (ℓ : Layout H) (m M : ℕ) (δ : ℝ) :=
  δ^2 + (m:ℝ) * ((M:ℝ)+1) * (ℓ.cost * 2)

structure Spacious (ℓ : Layout H) (m M k r q : ℕ) (δ : ℝ) : Prop where
  nonneg : 0 ≤ δ
  rate : 4^k*(r:ℝ) ≤ (ℓ.σ^k)^2
  room : budget ℓ m M δ * q < r * δ^2

omit [Fintype ι] in
theorem one_near (hs : ∀ i j, i ≠ j → ¬Near (ℓ.b^(k+1)) (a₀ i).2 (a₀ j).2) (x : Point) :
    ∑ u, flag (Near 12 (a₀ u).2 x) * δ^2 ≤ δ^2 := by
  have hu : (univ.filter fun u => Near 12 (a₀ u).2 x).card ≤ 1 := by
    refine card_le_one.mpr ?_
    intro i hi j hj
    by_contra hn
    apply hs i j hn
    refine ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm).mono ?_
    exact (show 12+12 ≤ ℓ.b from le_trans (by decide) (wide ℓ)).trans
      (Nat.le_self_pow (by omega) _)
  simp only [flag,ite_mul,one_mul,zero_mul,← sum_filter,sum_const,nsmul_eq_mul]
  exact mul_le_of_le_one_left (sq_nonneg _) (by exact_mod_cast hu)

theorem steady_some (ht : T ⊆ P) (hp : OnCuts P)
    (hg : Spacious ℓ m M k r P.card δ)
    (hs : ∀ i j, i ≠ j → ¬Near (ℓ.b^(k+1)) (a₀ i).2 (a₀ j).2) :
    ∃ u, Steady ℓ A₀ I δ (a₀ u) := by
  let g (u : Fin r) (z : Port p N M) := flag (Near 12 (a₀ u).2 (B₀.region z)) * δ^2
  let w (u : Fin r) (j : Fin m) (i : Fin (M+1)) :=
    flag (flicker ℓ A₀ I δ j i (a₀ u)) * δ^2
  have hn (u z) : 0 ≤ g u z := mul_nonneg (flag_nonneg _) (sq_nonneg _)
  have hw (u j i) : 0 ≤ w u j i := mul_nonneg (flag_nonneg _) (sq_nonneg _)
  by_contra! he
  have hv (u) : δ^2 ≤ (∑ z ∈ P, g u z) + ∑ j, ∑ i, w u j i := by
    by_contra! hu
    apply he u
    constructor
    · intro z hz hh
      have ht : g u z = δ^2 := by unfold g; rw [flag_one hh,one_mul]
      exact hu.not_ge (ht.ge.trans (le_add_of_le_of_nonneg
        (single_le_sum (fun z _ => hn u z) hz)
        (sum_nonneg fun j _ => sum_nonneg fun i _ => hw u j i)))
    intro j i y hy
    by_contra! hi
    have ht : w u j i = δ^2 := by unfold w; rw [flag_one ⟨y,hy,hi⟩,one_mul]
    exact hu.not_ge (ht.ge.trans (le_add_of_nonneg_of_le (sum_nonneg fun z _ => hn u z)
      ((single_le_sum (f := w u j) (fun i _ => hw u j i) (mem_univ i)).trans
        (single_le_sum (f := fun j => ∑ i, w u j i)
          (fun j _ => sum_nonneg fun i _ => hw u j i) (mem_univ j)))))
  have hu := sum_le_sum (s := univ) fun u _ => hv u
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,sum_add_distrib,sum_comm,
    sum_comm (f := fun u j => ∑ i, w u j i)] at hu
  have hh j : ∑ u, ∑ i, w u j i ≤ ∑ _i : Fin (M+1), ℓ.cost * (2*P.card) := by
    rw [sum_comm]
    exact sum_le_sum fun i _ => flicker_bill I ht hp hg.rate hs hg.nonneg j i
  apply hg.room.not_ge
  refine hu.trans ((add_le_add (sum_le_sum fun z _ => one_near (δ := δ) hs (B₀.region z))
    (sum_le_sum fun j _ => hh j)).trans_eq ?_)
  simp only [budget,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,Nat.cast_add,Nat.cast_one]
  ring

end Stack
end Atlas
end Mott
