module

public import Sweep.PrefixFilm

/-! # Disintegrating the physical law on one proper subinterval -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott
set_option synthInstance.maxSize 512

variable {E U Ω : Type} {n m k L : ℕ}

variable {τ : Type} {p d K : ℕ} [NeZero K]

open BoxGrid Chime
variable {H N M R b a k₀ j C S : ℕ} {θ ε : ℝ}
variable [NeZero L] [NeZero (3*H)] [NeZero p] [DecidableEq τ]

open Atlas
variable {r h w : ℝ} {ℓ : Layout H}

namespace Atlas

def StripApplies (ℓ : Layout H) (N M C S : ℕ) (ε : ℝ) (f : Tip (Site L) p → ℝ)
    (g : (Point → Prop) → ℝ) (A : Point → Prop) :=
  ∀ {ι : Type} [DecidableEq ι] [Fintype ι] {F : Atlas ι p N M H}
    {u : Occ (Site L) p} {σ : Toss ι → Wiring p},
    F.Strip ℓ A u σ C S ε → (fair ι).law.eval (fun c => f (u,σ c)) ≤ g A

end Atlas

open Atlas
variable {f : Tip (Site L) p → ℝ} {g : (Point → Prop) → ℝ} {A : Point → Prop}
variable {α : Stamp N M ≃ τ} [Fintype τ]

namespace Book

theorem strip_conditional (B : Book τ L K n m p d) (garden : Garden H L)
    (ho : StrictMono (fun i => B.cal.layer (α (finProdFinEquiv.symm i))))
    (hu : Sheet ℓ N M R b k₀ j C S θ ε)
    (hz : ℓ.zoned L) (hc : Costs ℓ M C S ε)
    (hb : 2*(C+S) ≤ M)
    (hh : options M H ℓ.B ℓ.K * ε^(ℓ.K/2) ≤ ε^32768)
    (hA : A = ℓ.dual garden B.cal B.two B.large (hu.plan.run α)
      (hu.plan.run ((reflectTime N M).trans α)) θ B.bag)
    (ha : StripApplies ℓ N M C S ε f g A) :
    (spool B.slots B.z).eval (fun π => expandTip f (initial B.z) (turn π)) ≤ g A := by
  rw [← B.align_law,← Weighted.positive_eval]
  refine Weighted.eval_upper _ (by rw [Weighted.positive_total,spool_total]) ?_
  intro π hπ
  have ht := B.aligned (B.chart.follows_of_ne (mem_filter.mp hπ).2)
  obtain ⟨F,hF⟩ := B.strip garden α ht ho hu hz hc hb hh hA
  simp only [B.observable]
  exact ha hF

end Book

namespace MeshLaw

variable (P : MeshLaw p ((n+1)*(m+1)) (cubicRates L r) h (w/((n+1:ℕ):ℝ)))

theorem strip_conditional (cal : Calendar τ m d) (hk : 2 ≤ K) (hL : 3 ≤ L) (hp : p ≤ K)
    (garden : Garden H L)
    (ho : StrictMono (fun i => cal.layer (α (finProdFinEquiv.symm i))))
    (hu : Sheet ℓ N M R b k₀ j C S θ ε)
    (hz : ℓ.zoned L) (hc : Costs ℓ M C S ε)
    (hb : 2*(C+S) ≤ M)
    (hh : options M H ℓ.B ℓ.K * ε^(ℓ.K/2) ≤ ε^32768)
    (ha : ∀ A, StripApplies ℓ N M C S ε f g A) :
    P.law.eval f ≤ (P.histories K).eval (fun z =>
      g (ℓ.dual garden cal hk hL (hu.plan.run α)
      (hu.plan.run ((reflectTime N M).trans α)) θ (pieces (cubicGraph L) z))) := by
  rw [P.law_eval hp]
  refine (P.histories K).eval_mono fun z hz' => ?_
  have hw : canonW p (cubicRates L r) h (w/((n+1:ℕ):ℝ)) z ≠ 0 := (mem_filter.mp hz').2
  exact (registerFilm cal hk hL hp hw).strip_conditional garden (α := α) ho hu hz hc hb hh rfl (ha _)

end MeshLaw
end Mott

