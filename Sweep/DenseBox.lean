module

public import Sweep.DenseSeed
public import Sweep.MarkedRoot

/-! # Retaining a size cut during the repeated root test -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott.Wind
set_option synthInstance.maxSize 512

open BoxGrid Chime
open scoped Fin.NatCast

variable {E : Type} {ι : Type} [DecidableEq ι] {p N M H B R W a d b K S : ℕ}
  {x y X Z : Point} {z v : Port p N M} {i : Fin (M+1)}
  {T E₀ P : Finset (Port p N M)} {c : Toss ι} {Y : Survey (Port p N M)}

open Atlas
variable {F : Atlas ι p N M H} {A : Point → Prop}
  {ℓ : Layout H} {G : ℕ → Point → Prop} {U : Finset Point}
  {C : ℕ} {ε q δ : ℝ}

variable {V : Finset Point} {f : Point → Point}
variable [Fintype ι]

variable {L g u Z₀ m k t : ℕ} {ζ η ρ : ℝ} {α : Fin p}
  {D₀ : Toss ι → Prop}



variable {i₀ : Fin (M+1)} {l j : ℕ} {Q : Toss ι → Point → ℝ}
  {centres : Site t → Point → Point}


variable {p₀ : ℕ} [NeZero L] [NeZero p₀] {a₀ : Fin p₀} {q₀ : Tip (Site L) p₀}

variable {Fs : ℕ → Atlas ι p N M H} {As : ℕ → Point → Prop}
  {rates loss : ℕ → ℝ} {copies : ℕ → ℕ}

theorem reach_density (h : Climb ℓ g u Z₀ L)
    (d : RowChain Fs ℓ As j C S t m rates loss copies ζ i₀)
    (hw : 4*m ≤ 2^(8*u)) (ht : DeepTile M ℓ t)
    {a : Toss ι → Fin p₀} {Q : Toss ι → Tip (Site L) p₀}
    (ξ : ℝ) (hr : ∀ c, RootRead ℓ (As 0) (Fs 0) z c (a c) (Q c)) :
    (fair ι).law.eval (fun c => markedBox ξ ζ (ℓ.area L (212*u)) (a c) (Q c)) ≤
      (fair ι).law.event (fun c => allDense Fs ℓ As z j c ∧
        2*ξ*p₀ < ((orbit (Q c).2 (a c)).card:ℝ)) +
        2*lacks ℓ (212*u) (fine u) (As 0) + ((j:ℝ)+2)/Z₀ := by
  have hq := d.quota 0 (Nat.zero_le _)
  have := hq.nonzero
  refine d.dense_seed h hw z (midpoint_valid ht) _ ?_ ?_
  · intro c
    unfold markedBox
    split
    next hh => rw [flag_one hh]; exact (Weighted.event_le _ _).trans_eq (unif_total _)
    next hh => rw [flag_zero hh]
  · intro c
    unfold markedBox
    split
    · exact select_rows ht (d.season 0 (Nat.zero_le _)).forward.sound (hr c) i₀ (fine_sub u)
        hq.loss hq.rate
    exact mul_nonneg zero_le_two (Weighted.eval_nonneg _ fun _ _ => Weighted.event_nonneg _ _)

end Mott.Wind

