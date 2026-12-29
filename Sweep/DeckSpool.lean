module

public import Sweep.DenseChance

/-! # Mean winding on certified cycles, with one uniform root for the strip tests -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott.Wind
set_option synthInstance.maxSize 512

open BoxGrid Chime Atlas

variable {L H R n m p d N M κ l₀ : ℕ} [NeZero L]
  {X Y x y : Point} {i : Axis} {s t δ : Site L} {ℓ : Layout H}
  {τ : Type} {K : ℕ} [NeZero K] [NeZero p] [Fintype τ] [DecidableEq τ]
  {B : Book (Fin (κ+1) × τ) L K n m p d} {j : B.Mark} {b : Fin (κ+1)}
  {v v' : Port p n m} {l l' : Stamp n m} {a a' : Fin ((κ+1)*p)}
  {α : Stamp N M ≃ τ} {h k : Stamp N M} {E : Weeks κ l₀ m}
  {t₀ : Fin (N+1)} {i₀ : Fin (M+1)}

open Signal Recorder

variable {g₀ u₀ z₀ : ℕ} {θ ξ γ r₀ h₀ w₀ s₀ : ℝ}

theorem dense_spool (hc : Climb ℓ g₀ u₀ z₀ L) (hx : ℓ.o = fun _ => 2)
    (ho : StripOrder B E α) (hM : 0 < M) (hξ : 0 < ξ) (ht : 0 ≤ θ) (i : Axis) :
    2*θ*Signal.area ℓ (ξ/3) * (∑ b, B.denseProb E b α ξ ℓ i) -
      θ^2 * (expense ℓ (ξ/3) (Plots.budget ℓ.b) * (L:ℝ)^3 * ↑(κ+1:ℕ)) ≤
    (spool B.slots B.z).eval (Signal.Value (B := B) i (ξ/3)) := by
  rw [← B.align_law]
  simp only [Book.denseProb,← Weighted.eval_sum]
  rw [← Weighted.eval_mul,← Weighted.const_eval _ (spool_total B.slots B.z) (θ^2 * _),
    ← Weighted.eval_sub]
  conv_lhs => rw [← Weighted.positive_eval]
  conv_rhs => rw [← Weighted.positive_eval]
  refine Weighted.eval_mono _ fun π hπ => ?_
  rw [← Weighted.eval_mul,← Weighted.const_eval _ (unif_total (Fin p)) (θ^2 * _),← Weighted.eval_sub]
  refine Weighted.eval_upper _ (unif_total _) fun a _ => ?_
  have ha := B.aligned (B.chart.follows_of_ne (mem_filter.mp hπ).2)
  let D : Signal B := ⟨B.straight π,fun _ => false,i,a,ha⟩
  refine D.deck_gain hc hx ho hM (by positivity : 0 < ξ/3) ht ?_
  rintro b c ⟨_,h,he⟩
  exact ⟨h,(show 6*(ξ/3)*(p:ℝ) = 2*ξ*p by ring).trans_le he.le⟩

theorem dense_mesh (hc : Climb ℓ g₀ u₀ z₀ L) (hx : ℓ.o = fun _ => 2) (hξ : 0 < ξ) (ht : 0 ≤ θ)
    (E : Weeks κ l₀ m) (cal : Calendar τ l₀ d) (hM : 0 < M)
    (ho : StrictMono (fun i => cal.layer (α (finProdFinEquiv.symm i))))
    (hk : 2 ≤ K) (hL : 3 ≤ L) (hp : L^3 ≤ K)
    (P : MeshLaw (L^3) ((n+1)*(m+1)) (cubicRates L r₀) h₀ (w₀/((n+1:ℕ):ℝ)))
    (hr : 0 ≤ r₀) (hw : 0 ≤ w₀)
    (i : Axis) :
    2*θ*Signal.area ℓ (ξ/3) * (∑ b, Book.meshDense E b α ξ cal hk hL hp P ℓ i) -
      θ^2 * (expense ℓ (ξ/3) (Plots.budget ℓ.b) * (L:ℝ)^3 * ↑(κ+1:ℕ)) ≤
      meshMean squares (sizeCut (L^3) (ξ/3)) L K hp n m 0 hr hw i := by
  rw [value_shift hp n m 0 h₀,meshMean,actual,Weighted.joint_eval]
  simp only [Book.meshDense,← Weighted.eval_sum]
  rw [← Weighted.eval_mul,← Weighted.const_eval _ (P.histories_total hp) (θ^2 * _),
    ← Weighted.eval_sub]
  refine (P.histories K).eval_mono fun z hz => ?_
  have he : canonW (L^3) (cubicRates L r₀) h₀ (w₀/((n+1:ℕ):ℝ)) z ≠ 0 := (mem_filter.mp hz).2
  simp only [dite_eq_left he,Weighted.positive_eval]
  exact dense_spool (B := registerFilm (E.book cal) hk hL hp he) hc hx
    (order_of_book (E := E) rfl ho) hM hξ ht i

end Mott.Wind

