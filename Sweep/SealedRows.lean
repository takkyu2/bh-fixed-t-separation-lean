module

public import Sweep.Seal

/-! # A separated sample estimate for the remaining current -/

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



variable {κ : Type} {tag : Fin p → κ} {j : κ} {Y' : Survey (Port p N M)}
  [Fintype ι] (I : Current Y F.machine P c)
variable {P₀ : Finset (Port p N M)}
namespace OpenGround
variable (h : F.OpenGround ℓ Y' P₀ c G) (r : F.TransferAt c Y Y' P P₀)
  (hj : ∀ x, tag (F.name x) = j)
  {V : Finset E} {f : E → Point} {D : ℝ} {w : E → ℝ}
include h r hj

theorem sealed_row (hi : i ≠ 0) (hd : 0 ≤ D) (hs : ℓ.light D V (parent H ∘ f))
    (hn : (V.card:ℝ) ≤ D*ℓ.capacity)
    (hf : ∀ v ∈ V, F.sampleAt ℓ Y P c G i (f v)) :
    ∑ v ∈ V, F.value I i (f v)^2 ≤ ℓ.cost * D * partDebit I tag j i := by
  obtain ⟨Z,hz,ha,hm,hp,he⟩ := h.absorb
  have hw (x : Point) (hx : parent H x ∈ Z) (_ : F.stays Y P c i x) :
      F.value I i x = 0 := by
    have hh : F.mark i x ∈ F.pins Z := mem_pins hx ℓ.width
    rw [value,I.pin (r.more (hp hh)),flag_zero (fun ha => disjoint_right.mp he hh (r.seed ▸ ha))]
  exact (r.terrain h.inspect h.place (h.fit i hi) I r.points).sample ℓ.side ℓ.scale ℓ.growth h.layers
    hd hs hf hz ha hw (by exact_mod_cast hm) hn (part_bill I hj i)

theorem sealed_each (hd : 0 ≤ D) (hs : ℓ.light D V f) (hn : (V.card:ℝ) ≤ D*ℓ.capacity)
    (hw : ∀ v ∈ V, 0 ≤ w v)
    (hf : ∀ v ∈ V, i ∈ openRows ℓ I G (f v) (w v)) :
    ∑ v ∈ V, (w v)^2 ≤ ℓ.cost * D * partDebit I tag j i := by
  by_cases hv : V.Nonempty
  · obtain ⟨v,hv⟩ := hv
    have hi := (mem_filter.mp (hf v hv)).2.1
    choose! q hq using fun v hv => (mem_filter.mp (hf v hv)).2.2
    have ht : ℓ.light D V (parent H ∘ q) := Sparse.congr hs fun v hv => (hq v hv).1
    exact (sum_le_sum (fun v hv => pow_le_pow_left₀ (hw v hv) (hq v hv).2.2 2)).trans
      (h.sealed_row I r hj hi hd ht hn fun v hv => (hq v hv).2.1)
  rw [not_nonempty_iff_eq_empty.mp hv,sum_empty]
  exact mul_nonneg (mul_nonneg ℓ.nonneg hd) (part_pos I tag j i)

theorem sealed_high (hd : 0 ≤ D) (hs : ℓ.light D V f) (hn : (V.card:ℝ) ≤ D*ℓ.capacity)
    (hw : ∀ v ∈ V, 0 ≤ w v)
    (hf : ∀ v ∈ V, S ≤ (openRows ℓ I G (f v) (w v)).card) :
    S * (∑ v ∈ V, w v ^ 2) ≤ ℓ.cost * D * ∑ i, partDebit I tag j i := by
  let U := fun i => V.filter (fun v => i ∈ openRows ℓ I G (f v) (w v))
  have hr (i) : ∑ v ∈ U i, w v ^ 2 ≤ ℓ.cost * D * partDebit I tag j i :=
    h.sealed_each I r hj hd (Sparse.mono hs (filter_subset _ _))
      ((Nat.cast_le.mpr (card_filter_le _ _)).trans hn)
      (fun _ hv => hw _ (mem_filter.mp hv).1) (fun _ hv => (mem_filter.mp hv).2)
  refine le_trans ?_ ((sum_le_sum (s := univ) (fun i _ => hr i)).trans ?_)
  · unfold U; simp only [sum_filter]
    rw [sum_comm,mul_sum]
    refine sum_le_sum fun v hv => ?_
    rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hf v hv)) (sq_nonneg _)
  rw [← mul_sum]

end OpenGround
end Atlas
end Mott

