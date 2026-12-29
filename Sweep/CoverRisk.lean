module

public import Sweep.CoverGate
public import Sweep.ProbeBoard

/-! # Risk of losing comparison or total contacts on the same configuration -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott
set_option synthInstance.maxSize 512



variable {τ : Type} {L K p n m k l₀ d N M : ℕ}


open Chime BoxGrid Atlas
variable [NeZero K] [NeZero L] {T H R b₀ k₀ j a C S J : ℕ} {θ ε : ℝ}

namespace Book
variable (B : Book (Fin (k+1) × τ) L K n m p d)
  (h : Weeks k l₀ m) {b f : Fin (k+1)} {i : B.Mark} {π : Reel p n m}
  (α : Stamp N M ≃ τ)

variable [NeZero (3*H)] [NeZero p] [DecidableEq τ]
  (ha : B.Aligned π) (g : Garden H L) (off : Site L) (w : Fin (k+1) → Point → τ → Chime (3*H))
  (ξ : Wiring ((k+1)*p)) {ℓ : Layout H} {A₀ : Fin (k+1) → Point → Prop}


open Stack Wind.Resolvent Sweep.Chain
variable {D : Calendar τ l₀ d} {c : Toss B.Mark} {l F m₀ : ℕ}


variable {a₁ a₂ : Fin p}
  {V : Toss B.Mark → Port ((k+1)*p) N M → Fin p}

variable [Fintype τ] {P : Finset (activeFilm B)} {x : activeFilm B} {o : Site L}

open Cylinder
variable {η : ℝ} {m₁ : ℕ}
variable (hu : Sheet ℓ N M R b₀ k₀ j C S θ ε)

include ha in
theorem gate_cover_risk (hcal : B.cal = h.book D)
    (ho : StrictMono (fun i => D.layer (α (finProdFinEquiv.symm i))))
    (hz : ℓ.zoned L) (hc : Costs ℓ M C S ε)
    (hb : 2*(C+S) ≤ M) (hh : options M H ℓ.B ℓ.K * ε^(ℓ.K/2) ≤ ε^32768)
    (ht : k+1 ≤ ℓ.b^ℓ.n) (hd : Stack.roomy ℓ (k+1) M (week (k+1) N M * F))
    (hs : GateSizes ℓ k N M l J m₀ m₁ L η)
    (hy : B.lit h α g hu) (hJ : B.crowdedFilm J) :
    coverRisk (smallCircuit B π) η B.placed (gateCost ℓ k N M l J) m₁ F ≤
      (L:ℝ)^3 * roofLoss ℓ ε + ((L:ℝ)^3 * (p:ℝ)^2) * roofLoss ℓ ε +
      ((#(activeFilm B):ℝ) + (#(activeFilm B):ℝ)^2) * Real.exp (-η*F) := by
  let E (c : Toss B.Mark) := ∀ off,
    B.established h α ha g off ℓ (week (k+1) N M * F) c
  have hE : (fair B.Mark).law.event (fun c => ¬E c) ≤ (L:ℝ)^3 * roofLoss ℓ ε := by
    refine ((fair B.Mark).law.event_union univ (fun off c =>
      ¬B.established h α ha g off ℓ (week (k+1) N M * F) c) ?_).trans ?_
    · intro c _ hn
      obtain ⟨off,hf⟩ := not_forall.mp hn
      exact ⟨off,mem_univ _,hf⟩
    simpa only [sum_const,card_univ,site_card,Nat.cast_pow,nsmul_eq_mul] using
      sum_le_sum (s := univ) fun off _ =>
        B.establish h α ha g off hcal ho hu hz hc hb hh ht hd (hy off)
  let G (c : Toss B.Mark) := ∀ off a b,
    B.gateReady h α ha g off ℓ (week (k+1) N M * F) a b c
  have hG : (fair B.Mark).law.event (fun c => ¬G c) ≤
      ((L:ℝ)^3 * (p:ℝ)^2) * roofLoss ℓ ε := by
    let bad := fun (u : Site L × Fin p × Fin p) c =>
      ¬B.gateReady h α ha g u.1 ℓ (week (k+1) N M * F) u.2.1 u.2.2 c
    refine ((fair B.Mark).law.event_union univ bad ?_).trans ?_
    · intro c _ hn
      unfold G at hn
      push Not at hn
      obtain ⟨off,a,b,hf⟩ := hn
      exact ⟨(off,a,b),mem_univ _,hf⟩
    simpa only [bad,sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,site_card,
      Nat.cast_pow,Nat.cast_mul,nsmul_eq_mul,sq] using
      sum_le_sum (s := univ) fun (u : Site L × Fin p × Fin p) _ =>
        B.gate_establish h α ha g u.1 u.2.1 u.2.2 hcal hu hz hc hb hh ht hd (hy u.1)
  rw [coverRisk,Fintype.card_coe]
  refine add_le_add_left ?_ _
  refine le_trans ((fair B.Mark).law.event_mono ?_)
    (((fair B.Mark).law.event_or (fun c => ¬E c) (fun c => ¬G c)).trans (add_le_add hE hG))
  intro c _ hu'
  by_contra! hn
  exact hu'.elim (B.gate_sound h α ha g hcal ho hz hs hn.1 hn.2 hJ)
    (B.gate_cover h α ha g hcal ho hz hs hn.1 hn.2 hJ)

end Book
end Mott
