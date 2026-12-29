module

public import Sweep.Guarded
public import Sweep.ChartRisk

/-! # Conditioning on the film, the wiring and a uniform root -/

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

def onStrip (ℓ : Layout H) (i : Axis) (r : Fin p) (π : Reel p n m) (c : Toss B.Mark) :=
  ∃ hp : B.Aligned π, B.linked h b α hp g ℓ i r c

def stripProb (ℓ : Layout H) (i : Axis) :=
  (spool B.slots B.z).eval fun π =>
    (unif (Fin p)).eval fun r =>
    (fair B.Mark).law.event (B.onStrip h b α g ℓ i r (B.straight π))

theorem align_strip (hcal : B.cal = h.book D) (hc : Climb ℓ g₀ u₀ z₀ L)
    (e : CircuitPlan ℓ M C S t₀ m₀ u₀ ε ζ rates loss copies)
    (hu : Sheet ℓ N M R b₀ k₀ j C S θ ε) (hz : ℓ.zoned L)
    (ho : StrictMono (fun i => D.layer (α (finProdFinEquiv.symm i)))) (i : Axis) :
    (spool B.slots B.z).eval (fun π => expandTip (uniformBox ζ (ℓ.area L (212*u₀)))
      (initial (Recut.move (h.time b 0) _ B.z)) (turn (Recut.move (h.time b 0) _ π))) ≤
      B.stripProb h b α g ℓ i + fee ℓ i u₀ z₀ (B.atStrip h b α g ℓ i hu) := by
  rw [← B.align_law,stripProb,← Weighted.const_eval _ (spool_total B.slots B.z)
    (fee ℓ i u₀ z₀ _),← Weighted.eval_add]
  conv_lhs => rw [← Weighted.positive_eval]
  conv_rhs => rw [← Weighted.positive_eval]
  apply Weighted.eval_mono
  intro π hπ
  have ht := B.aligned (B.chart.follows_of_ne (mem_filter.mp hπ).2)
  simp only [Recut.averaged (h.time b 0) B]
  rw [Weighted.eval_swap,← Weighted.const_eval _ (unif_total (Fin p)) (fee ℓ i u₀ z₀ _),
    ← Weighted.eval_add]
  apply Weighted.eval_mono
  intro r _
  refine (B.strip_link h b α ht g hcal hc e hu hz ho i r).trans (add_le_add ?_ le_rfl)
  exact Weighted.event_mono _ fun _ _ he => ⟨ht,he⟩

variable {r₀ h₀ w₀ : ℝ} (cal : Calendar τ l₀ d) (hk : 2 ≤ K) (hL : 3 ≤ L) (hp : p ≤ K)
  (P : MeshLaw p ((n+1)*(m+1)) (cubicRates L r₀) h₀ (w₀/((n+1:ℕ):ℝ)))

def meshStrip (ℓ : Layout H) (i : Axis) :=
  (P.histories K).eval fun z =>
    if hz : canonW p (cubicRates L r₀) h₀ (w₀/((n+1:ℕ):ℝ)) z ≠ 0 then
      (registerFilm (h.book cal) hk hL hp hz).stripProb h b α g ℓ i
    else 0

theorem mesh_link (hc : Climb ℓ g₀ u₀ z₀ L)
    (e : CircuitPlan ℓ M C S t₀ m₀ u₀ ε ζ rates loss copies)
    (hu : Sheet ℓ N M R b₀ k₀ j C S θ ε) (hz : ℓ.zoned L)
    (ho : StrictMono (fun i => cal.layer (α (finProdFinEquiv.symm i)))) (i : Axis) :
    P.law.eval (uniformBox ζ (ℓ.area L (212*u₀))) ≤
      meshStrip h b α g cal hk hL hp P ℓ i +
        (P.histories K).eval (fun z => fee ℓ i u₀ z₀ fun a =>
          examined ℓ g (sh L ℓ i a) h (h.book cal) hk hL b (hu.plan.run α)
          (hu.plan.run ((reflectTime N M).trans α)) θ (pieces (cubicGraph L) z)) := by
  rw [Recut.sample (h.time b 0) hp,meshStrip,← Weighted.eval_add]
  apply Weighted.eval_mono
  intro z hz'
  have ht : canonW p (cubicRates L r₀) h₀ (w₀/((n+1:ℕ):ℝ)) z ≠ 0 := (mem_filter.mp hz').2
  rw [dite_eq_left ht]
  exact (registerFilm (h.book cal) hk hL hp ht).align_strip h b α g rfl hc e hu hz ho i

end Book
end Mott

