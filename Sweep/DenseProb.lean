module

public import Sweep.DenseWatch
public import Sweep.ChartRisk

/-! # Unconditional probability of a certified long cycle in a fixed strip -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott
set_option synthInstance.maxSize 512

variable {τ : Type} {L K p n m k l₀ d N M : ℕ}


open Wind Chime BoxGrid Atlas
variable [NeZero K] [NeZero L] {T H R b₀ k₀ j a C S J : ℕ} {θ ε : ℝ}

namespace Book
variable (B : Book (Fin (k+1) × τ) L K n m p d)
  (h : Weeks k l₀ m) (b : Fin (k+1)) {i : B.Mark} {π : Reel p n m}
  (α : Stamp N M ≃ τ)

variable [NeZero (3*H)] [NeZero p] [DecidableEq τ]
  (ha : B.Aligned π) (g : Garden H L) (off : Site L) (w : Point → τ → Chime (3*H))
  (ξ : Wiring ((k+1)*p)) {ℓ : Layout H} {A : Point → Prop}


variable {ζ : ℝ} {u₀ g₀ z₀ m₀ t₀ : ℕ} {rates loss : ℕ → ℝ} {copies : ℕ → ℕ}
  {v : ℕ → Point → τ → Chime (3*H)} {A₀ : ℕ → Point → Prop}
  {D : Calendar τ l₀ d} {i : Axis} {i₀ : Fin (M+1)}

variable [Fintype τ]

variable (ρ : ℝ)

def inspected (ℓ : Layout H) (i : Axis) (r : Fin p) (π : Reel p n m) (c : Toss B.Mark) :=
  ∃ ha : B.Aligned π, (Signal.mk π c i r ha).inspected h b α ℓ ∧
    2*ρ*p < ((orbit (turn (B.contacts.replace c π)) r).card:ℝ)

def denseProb (ℓ : Layout H) (i : Axis) :=
  (spool B.slots B.z).eval fun π =>
    (unif (Fin p)).eval fun r =>
    (fair B.Mark).law.event (B.inspected h b α ρ ℓ i r (B.straight π))

theorem align_dense (hcal : B.cal = h.book D) (hc : Climb ℓ g₀ u₀ z₀ L)
    (e : CircuitPlan ℓ M C S t₀ m₀ u₀ ε ζ rates loss copies)
    (hu : Sheet ℓ N M R b₀ k₀ j C S θ ε) (hz : ℓ.zoned L)
    (ho : StrictMono (fun i => D.layer (α (finProdFinEquiv.symm i)))) (i : Axis) :
    (spool B.slots B.z).eval (fun π => expandTip (uniformMarked ρ ζ (ℓ.area L (212*u₀)))
      (initial (Recut.move (h.time b 0) _ B.z)) (turn (Recut.move (h.time b 0) _ π))) ≤
      B.denseProb h b α ρ ℓ i + Plots.charge ℓ i u₀ z₀ (B.atStrip h b α g ℓ i hu) := by
  rw [← B.align_law,denseProb,← Weighted.const_eval _ (spool_total B.slots B.z)
    (Plots.charge ℓ i u₀ z₀ _),← Weighted.eval_add]
  conv_lhs => rw [← Weighted.positive_eval]
  conv_rhs => rw [← Weighted.positive_eval]
  apply Weighted.eval_mono
  intro π hπ
  have ht := B.aligned (B.chart.follows_of_ne (mem_filter.mp hπ).2)
  simp only [Recut.average_marked (h.time b 0) B]
  rw [Weighted.eval_swap,← Weighted.const_eval _ (unif_total (Fin p)) (Plots.charge ℓ i u₀ z₀ _),
    ← Weighted.eval_add]
  apply Weighted.eval_mono
  intro r _
  refine (B.strip_watch h b α ht g hcal hc e hu hz ho i r ρ).trans (add_le_add ?_ le_rfl)
  exact Weighted.event_mono _ fun _ _ he => ⟨ht,he⟩

variable {r₀ h₀ w₀ : ℝ} (cal : Calendar τ l₀ d) (hk : 2 ≤ K) (hL : 3 ≤ L) (hp : p ≤ K)
  (P : MeshLaw p ((n+1)*(m+1)) (cubicRates L r₀) h₀ (w₀/((n+1:ℕ):ℝ)))

def meshDense (ℓ : Layout H) (i : Axis) :=
  (P.histories K).eval fun z =>
    if hz : canonW p (cubicRates L r₀) h₀ (w₀/((n+1:ℕ):ℝ)) z ≠ 0 then
      (registerFilm (h.book cal) hk hL hp hz).denseProb h b α ρ ℓ i
    else 0

theorem mesh_watch (hc : Climb ℓ g₀ u₀ z₀ L)
    (e : CircuitPlan ℓ M C S t₀ m₀ u₀ ε ζ rates loss copies)
    (hu : Sheet ℓ N M R b₀ k₀ j C S θ ε) (hz : ℓ.zoned L)
    (ho : StrictMono (fun i => cal.layer (α (finProdFinEquiv.symm i)))) (i : Axis) :
    P.law.eval (uniformMarked ρ ζ (ℓ.area L (212*u₀))) ≤
      meshDense h b α ρ cal hk hL hp P ℓ i +
        (P.histories K).eval (fun z => Plots.charge ℓ i u₀ z₀ fun a =>
          examined ℓ g (sh L ℓ i a) h (h.book cal) hk hL b (hu.plan.run α)
          (hu.plan.run ((reflectTime N M).trans α)) θ (pieces (cubicGraph L) z)) := by
  rw [Recut.sample (h.time b 0) hp,meshDense,← Weighted.eval_add]
  apply Weighted.eval_mono
  intro z hz'
  have ht : canonW p (cubicRates L r₀) h₀ (w₀/((n+1:ℕ):ℝ)) z ≠ 0 := (mem_filter.mp hz').2
  rw [dite_eq_left ht]
  exact (registerFilm (h.book cal) hk hL hp ht).align_dense h b α g ρ rfl hc e hu hz ho i

end Book
end Mott

