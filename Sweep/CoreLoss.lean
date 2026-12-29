module

public import Sweep.Reindex

/-! # Counting discarded positions in stratified interior samples -/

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

variable {ℓ : Layout H} [Fintype ι] [NeZero L] [NeZero p]
  {ε : ℝ} {C : ℕ} {u : Occ (Site L) p} {σ : Toss ι → Wiring p} {s : Site L}

variable {t l : ℕ}


namespace Layout

def central (ℓ : Layout H) (s : Site L) := coords s ∈ ℓ.core (parent H (coords s))
def gather (ℓ : Layout H) (A : Point → Prop) (s : Site L) := ℓ.usable A s ∧ ℓ.central s

theorem core_tiles (ℓ : Layout H) (X : Point) : ℓ.core X ⊆ tiles H X :=
  fun _ hx => (mem_tiles ℓ.width).mpr (core_deep hx).owner

theorem zoned.edge (hz : ℓ.zoned L) (hw : 2048*ℓ.B ≤ H) :
    (ℓ.whole L).eval (fun s => flag (¬ℓ.central s)) ≤ 1/128 := by
  let f := fun s : Site L => flag (¬ℓ.central s)
  have hm (X : Point) (hx : X ∈ ℓ.nodes 0) : (boxLaw L H X).eval f ≤ 1/128 := by
    have hp : X ∈ ℓ.blocks := by simpa only [nodes,Nat.sub_zero,blocks] using hx
    have hu (x : Point) (hh : x ∈ ℓ.core X) : f (wrap L x) = 0 := by
      have he := (core_deep hh).owner
      have ha : x ∈ ℓ.plot := plot_bottom.mpr (by rwa [he])
      apply flag_zero
      apply not_not.mpr
      rwa [central,hz.unwrap ha,he]
    have ht : ∑ x ∈ tiles H X, f (wrap L x) ≤ (H:ℝ)^3 - (↑(H-2*ℓ.B:ℕ):ℝ)^3 := by
      rw [← sum_sdiff (ℓ.core_tiles X),sum_eq_zero hu,add_zero]
      refine (sum_le_sum (fun x _ => (flag_unit _).2)).trans_eq ?_
      rw [sum_const,nsmul_eq_mul,mul_one,card_sdiff_of_subset (ℓ.core_tiles X),
        Nat.cast_sub (card_le_card (ℓ.core_tiles X)),tiles_card,
        show (ℓ.core X).card = (H-2*ℓ.B)^3 from cube_size _ _,Nat.cast_pow,Nat.cast_pow]
    have hh : 0 < (H:ℝ) := Nat.cast_pos.mpr ℓ.width
    have hc := core_fraction hw (ε := 0) le_rfl zero_le_one
    rw [sub_zero,mul_one,le_div_iff₀ (by positivity)] at hc
    rw [boxLaw_eval,div_le_iff₀ (by positivity)]
    linarith only [ht,hc]
  change (ℓ.whole L).eval f ≤ _
  rw [whole,← area_plot L (Nat.zero_le _)]
  apply (unif _).eval_upper (unif_total _)
  intro i _
  simpa only [area,sideAt,pow_zero,mul_one] using hm _ (root_mem ℓ 0 i)

theorem zoned.gather_loss (hz : ℓ.zoned L) (hw : 2048*ℓ.B ≤ H)
    (hl : l ≤ ℓ.d) (A : Point → Prop) :
    Mott.discarded (ℓ.area L l) (ℓ.gather A) ≤
      ℓ.vacancy A 0 + ℓ.capacity / ((ℓ.b^ℓ.d:ℕ):ℝ)^3 + 1/128 := by
  refine le_trans ?_ (add_le_add (hz.discarded hl A) (hz.edge hw))
  rw [Mott.discarded,Mott.discarded,area_plot L hl,area_plot L hl,whole,← Weighted.eval_add]
  refine (ℓ.whole L).eval_mono fun s _ => ?_
  unfold gather flag
  split_ifs <;> norm_num; tauto

end Layout
end Atlas
end Mott

