module

public import Sweep.PlantRealized

/-! # Conditional control under the full canonical mesh law -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott
set_option synthInstance.maxSize 512


variable {τ : Type} {L K p n m k l₀ d N M : ℕ}


open Chime BoxGrid Atlas

variable {H b R k₀ j C S : ℕ} [NeZero L] [NeZero p] [NeZero (3*H)]
  [DecidableEq τ] [Fintype τ] {θ ε : ℝ} {ℓ : Layout H}

def Atlas.StackApplies (ℓ : Layout H) (k N M C S : ℕ) (ε : ℝ) (f : Tip (Site L) p → ℝ)
    (g : (Fin (k+1) → Point → Prop) → ℝ) (A : Fin (k+1) → Point → Prop) :=
  ∀ {ι : Type} [DecidableEq ι] [Fintype ι]
    {B₀ B₁ : Stack ι (Fin (k+1)) ((k+1)*p) N M H}
    {u : Occ (Site L) p} {σ : Toss ι → Wiring p} {e P},
    Stack.Realized B₀ B₁ e ℓ A u σ C S ε P (Lane.initial k N M) →
      (fair ι).law.eval (fun c => f (u,σ c)) ≤ g A

variable [NeZero K] {f : Tip (Site L) p → ℝ} {g : (Fin (k+1) → Point → Prop) → ℝ}
  {A : Fin (k+1) → Point → Prop} {α : Stamp N M ≃ τ} {r μ w : ℝ}

namespace Book

theorem stack_conditional (B : Book (Fin (k+1) × τ) L K n m p d) (garden : Garden H L)
    (h : Weeks k l₀ m) {D : Calendar τ l₀ d} (hcal : B.cal = h.book D)
    (ho : StrictMono (fun i => D.layer (α (finProdFinEquiv.symm i))))
    (hu : Sheet ℓ N M R b k₀ j C S θ ε)
    (hz : ℓ.zoned L) (hc : Costs ℓ M C S ε)
    (hb : 2*(C+S) ≤ M)
    (hh : options M H ℓ.B ℓ.K * ε^(ℓ.K/2) ≤ ε^32768)
    (hA : A = ℓ.stackTest garden h B.cal B.two B.large (hu.plan.run α)
      (hu.plan.run ((reflectTime N M).trans α)) θ B.bag)
    (ha : StackApplies ℓ k N M C S ε f g A) :
    (spool B.slots B.z).eval (fun π => expandTip f (initial B.z) (turn π)) ≤ g A := by
  rw [← B.align_law,← Weighted.positive_eval]
  refine Weighted.eval_upper _ (by rw [Weighted.positive_total,spool_total]) ?_
  intro π hπ
  have ht := B.aligned (B.chart.follows_of_ne (mem_filter.mp hπ).2)
  obtain ⟨_,_,_,_,hF⟩ := B.plant_realized h α ht garden hcal ho hu hz hc hb hh hA
  simp only [B.observable]
  exact ha hF

end Book

namespace MeshLaw

variable (P : MeshLaw p ((n+1)*(m+1)) (cubicRates L r) μ (w/((n+1:ℕ):ℝ)))

theorem stack_conditional (h : Weeks k l₀ m) (cal : Calendar τ l₀ d) (hk : 2 ≤ K) (hL : 3 ≤ L) (hp : p ≤ K)
    (garden : Garden H L)
    (ho : StrictMono (fun i => cal.layer (α (finProdFinEquiv.symm i))))
    (hu : Sheet ℓ N M R b k₀ j C S θ ε)
    (hz : ℓ.zoned L) (hc : Costs ℓ M C S ε)
    (hb : 2*(C+S) ≤ M)
    (hh : options M H ℓ.B ℓ.K * ε^(ℓ.K/2) ≤ ε^32768)
    (ha : ∀ A, StackApplies ℓ k N M C S ε f g A) :
    P.law.eval f ≤ (P.histories K).eval (fun z =>
      g (ℓ.stackTest garden h (h.book cal) hk hL (hu.plan.run α)
      (hu.plan.run ((reflectTime N M).trans α)) θ (pieces (cubicGraph L) z))) := by
  rw [P.law_eval hp]
  refine (P.histories K).eval_mono fun z hz' => ?_
  have hw : canonW p (cubicRates L r) μ (w/((n+1:ℕ):ℝ)) z ≠ 0 := (mem_filter.mp hz').2
  exact (registerFilm (h.book cal) hk hL hp hw).stack_conditional garden h (α := α) (D := cal) rfl ho hu hz hc hb hh rfl (ha _)

end MeshLaw
end Mott

