module

public import Sweep.ParcelFair

/-! # Averaging the comparison over a tiling -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Profile
set_option synthInstance.maxSize 512


open BoxGrid Marked Atlas
variable {L p C k a : ℕ} [NeZero L] {u : Occ (Site L) p} {q : Tip (Site L) p}
  {A B : Weighted (Site L)} {x : Site L} {i : Fin p} {R : ℕ} {η θ : ℝ}

variable {H m M l N : ℕ} {ℓ : Layout H} {A₀ : Fin m → Point → Prop}
  {D ε : ℝ} {T : Plan}
open Atlas.Stack
open Chime
variable {ι : Type} [DecidableEq ι] [Fintype ι]
  {C₀ S d : ℕ}
  {B₀ B₁ : Stack ι (Fin m) d N M H} {σ : Toss ι → Wiring p}
  {e : Perm (Port d N M)} {P : Finset (Port d N M)} {Z : Fin p ↪ Port d N M}
  [NeZero m]

def Plan.bound (T : Plan) (ℓ : Layout H) (m M C a : ℕ) (ε ν : ℝ) :=
  150*T.base ℓ m M C a ε + 900*C*(ℓ.fringe T.j T.n + ℓ.bulk T.j T.n * ν)

def field (T : Plan) (ℓ : Layout H) (l C a k : ℕ) (θ : ℝ) (q : Tip (Site L) p) :=
  (unif (ℓ.Index l)).eval (fun i => unpaid q C a k (T.rad ℓ) θ (ℓ.area L l i) (ℓ.whole L))

omit [NeZero m] [NeZero L] in
theorem Plan.bound_mono {v w : ℝ} (hv : v ≤ w) (T : Plan) (ℓ : Layout H) (m M C a : ℕ)
    (ε : ℝ) : T.bound ℓ m M C a ε v ≤ T.bound ℓ m M C a ε w := by
  have hb : 0 ≤ ℓ.bulk T.j T.n := Nat.cast_nonneg _
  unfold Plan.bound
  gcongr

omit [NeZero m] in
theorem compare_size (hz : ℓ.zoned L) (hl : l ≤ ℓ.d) (hη : 1/(ℓ.sideAt l:ℝ)^3 ≤ η) :
    sparse (ℓ.whole L) η ∧ ∀ i, sparse (ℓ.area L l i) η := by
  have hs : 0 < (ℓ.sideAt l:ℝ) := Nat.cast_pos.mpr (ℓ.side_pos _)
  have hh : ℓ.sideAt l ≤ ℓ.sideAt ℓ.d :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right ℓ.base_pos hl)
  have hu : 1/(ℓ.sideAt ℓ.d:ℝ)^3 ≤ 1/(ℓ.sideAt l:ℝ)^3 := by gcongr
  exact ⟨fun x => ((sparse_box hz (show ℓ.plot ⊆ ℓ.plot from Subset.rfl) x).trans hu).trans hη,
    fun i x => (sparse_box hz (fun _ h => Layout.root_plot hl i h) x).trans hη⟩

theorem field_bound (h : Realized B₀ B₁ e ℓ A₀ u σ C₀ S ε P Z)
    (hf : Fit T ℓ m M C k) (hc : 0 < C) (ha : a ≤ k) (θ : ℝ)
    (hl : l ≤ ℓ.d) (hη : 1/(ℓ.sideAt l:ℝ)^3 ≤ T.η) :
    (fair ι).law.eval (fun c => field T ℓ l C a k θ (u,σ c)) ≤
      T.bound ℓ m M C a ε (ℓ.vacancy4 (Cylinder.pad A₀) T.j) := by
  obtain ⟨hw,hs⟩ := compare_size h.zone hl hη
  unfold field
  rw [Weighted.eval_swap]
  refine ((unif _).eval_mono fun i _ => fair_bound h hf hc ha θ (hs i) hw).trans ?_
  rw [Weighted.eval_add,Weighted.const_eval _ (unif_total _),Weighted.eval_mul,Weighted.eval_add,
    Weighted.const_eval _ (unif_total _)]
  have he : (unif (ℓ.Index l)).eval (fun i => haze T ℓ A₀ (ℓ.area L l i)) =
      haze T ℓ A₀ (ℓ.whole L) := Layout.area_plot L hl _
  have hx : haze T ℓ A₀ (ℓ.whole L) ≤
      ℓ.fringe T.j T.n + ℓ.bulk T.j T.n * ℓ.vacancy4 (Cylinder.pad A₀) T.j :=
    h.zone.obscured4 (hf.scope.small.height.trans ℓ.height) T.n _
  rw [he,Plan.bound]
  linarith only [mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg C)]

end Mott.Profile
