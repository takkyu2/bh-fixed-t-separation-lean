module

public import Sweep.RowChart

/-! # Local edges of the periodically extended row voltage -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott.Wind.Signal
set_option synthInstance.maxSize 512

open BoxGrid Chime Atlas

variable {L H R n m p d N M κ l₀ : ℕ} [NeZero L]
  {X Y x y : Point} {i : Axis} {s t δ : Site L} {ℓ : Layout H}
  {τ : Type} {K : ℕ} [NeZero K] [NeZero p] [Fintype τ] [DecidableEq τ]
  {B : Book (Fin (κ+1) × τ) L K n m p d} {j : B.Mark} {b : Fin (κ+1)}
  {v v' : Port p n m} {l l' : Stamp n m} {a a' : Fin ((κ+1)*p)}
  {α : Stamp N M ≃ τ} {h k : Stamp N M} {E : Weeks κ l₀ m}
  {t₀ : Fin (N+1)} {i₀ : Fin (M+1)}

variable (D : Signal B)

variable [NeZero (3*H)] {g : Garden H L} {w : Point → τ → Chime (3*H)}
  {A : Point → Prop}


def allocation (b : Fin (κ+1)) (ℓ : Layout H) (s : Site L) :=
  travelCost ℓ.B ℓ.a * D.localBill b H s

omit [NeZero (3*H)] in
theorem allocation_pos (b : Fin (κ+1)) (ℓ : Layout H) (s : Site L) : 0 ≤ D.allocation b ℓ s :=
  mul_nonneg (travelCost_nonneg _ _) (D.bill_pos _ _ _)

omit [NeZero (3*H)] in
theorem allocation_sum (b : Fin (κ+1)) (ℓ : Layout H) :
    ∑ s, D.allocation b ℓ s ≤ travelCost ℓ.B ℓ.a * vicinityVolume H * D.stripExpense b := by
  unfold allocation
  rw [← mul_sum,mul_assoc]
  exact mul_le_mul_of_nonneg_left (D.bill_sum _ _) (travelCost_nonneg _ _)

theorem row_edge (hi₀ : i₀ ≠ 0) (ho : StripOrder B E α) (hz : ℓ.zoned L)
    (hp : B.Guarded E b α D.aligned g δ w ℓ D.root D.c A)
    (hx : Safe H (10*ℓ.B) (intact ℓ A) (coords (s-δ))) :
    controlsEdges D.axis (D.lineValue E b α i₀ (ℓ.B/16)) (D.allocation b ℓ) s := by
  intro t ht
  have hh := ℓ.gap
  have hg := ℓ.speed
  have hL := g.fits
  have h₁ := center_pad (hz _ hx.center.1) g.side
  have hn := separated_local (h₁.mono (by omega)) ht
  have hy := hx.shift hn (by omega : 1 + 8*ℓ.B ≤ 10*ℓ.B)
  have h₂ := center_pad (hz _ hy.center.1) g.side
  let R := ℓ.B/16
  have hr : R ≤ H := by unfold R; omega
  have hr' : 2*R < L := by unfold R; omega
  have hr₂ : 2+R ≤ H := by unfold R; omega
  have hl : 4 < L := by omega
  have hf := D.find_near hi₀ ho hz hp (s := s) (fun y h => hx _ (h.mono (by omega)))
  have hj := D.find_near hi₀ ho hz hp hy
  have hs := (D.nearest_ok hf).2.lift (h₁.mono hr)
  have hs' := (D.nearest_ok hj).2.lift (h₂.mono hr)
  have hk := (D.nearest_ok hf).1.2
  have hk' := (D.nearest_ok hj).1.2
  have hm := hx.shift hs (by unfold R; omega : R + 8*ℓ.B ≤ 10*ℓ.B)
  have hd := ((hs.symm.trans hn).trans hs').mono (by unfold R; omega : R+1+R ≤ ℓ.B/3)
  have he : increment D.axis (D.lineValue E b α i₀ (ℓ.B/16)) s t =
      D.rowVoltage α b δ (i₀,0) (D.tagAt E b (D.nearest E b α i₀ R s)) - D.rowVoltage α b δ (i₀,0) (D.tagAt E b (D.nearest E b α i₀ R t)) := by
    rw [increment,seam_sub hn B.large,← D.line_lift ho hf (h₁.mono hr₂) hr' hl,
      ← D.line_lift ho hj (h₂.mono hr₂) hr' hl]
    ring
  rw [he]
  have hd' : separation s (D.nearest E b α i₀ R s) ≤ 3*H :=
    (D.nearest_ok hf).2.length.trans (Nat.mul_le_mul_left _ hr)
  have hc := D.in_row_chart hi₀ ho hz hp hm hd (s := s)
    (by rwa [wrap_coords,sub_add_cancel]) (by rwa [wrap_coords,sub_add_cancel])
    (by rwa [wrap_coords,sub_add_cancel])
  rw [wrap_coords,sub_add_cancel,wrap_coords,sub_add_cancel] at hc
  exact hc

end Mott.Wind.Signal

