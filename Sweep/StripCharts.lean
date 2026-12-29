module

public import Sweep.StageAt

/-! # Two directional tests of the same strip in translated coordinates -/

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

def examined (ℓ : Layout H) (g : Garden H L) (off : Site L)
    (h : Weeks k l₀ m) (cal : Calendar (Fin (k+1) × τ) m d)
    (hk : 2 ≤ K) (hL : 3 ≤ L) (b : Fin (k+1))
    (G G' : Programme τ (M+1) R b₀ k₀ j) (θ : ℝ)
    (bag : Finset (Film (Site L) K n m)) (X : Point) :=
  X ∈ ℓ.blocks → h.pass cal b hk hL (sceneAt g off X).window
    (fun z => G.passes (sceneAt g off X).lens (tolerance ℓ.K) ℓ.a θ z ∧
      G'.passes (sceneAt g off X).lens (tolerance ℓ.K) ℓ.a θ z) bag

def atStrip (ℓ : Layout H) (i : Axis) (hu : Sheet ℓ N M R b₀ k₀ j C S θ ε) (a : ℕ) :=
  examined ℓ g (sh L ℓ i a) h B.cal B.two B.large b (hu.plan.run α)
    (hu.plan.run ((reflectTime N M).trans α)) θ B.bag

def course (ℓ : Layout H) (i : Axis) (v : ℕ → Point → τ → Chime (3*H)) (a : ℕ) :=
  B.stageAt h b α ha g (sh L ℓ i a) (v a) (Lane.next k (turn π))

def witnessed (ℓ : Layout H) (i : Axis) (v : ℕ → Point → τ → Chime (3*H))
    (A₀ : ℕ → Point → Prop) :=
  ∀ a X, ℓ.useful (A₀ a) X → B.BlockShows h b (sceneAt g (sh L ℓ i a) X) (v a X)


theorem chart_pair (hcal : B.cal = h.book D)
    (e : CircuitPlan ℓ M C S t₀ m₀ u₀ ε ζ rates loss copies)
    (hu : Sheet ℓ N M R b₀ k₀ j C S θ ε) (hz : ℓ.zoned L)
    (i : Axis) (hf : i₀.val = 1)
    (hA : A₀ = B.atStrip h b α g ℓ i hu) :
    ∃ v, B.witnessed h b g ℓ i v A₀ ∧ ∀ a ≤ chartCount ℓ.b,
      Wind.Matched (B.course h b α ha g ℓ i v a) ℓ (A₀ a) C S (rates a) i₀ := by
  have hx (a X) (ht : ℓ.useful (A₀ a) X) := accepted ht
  have hm (a : ℕ) := B.stage_screens h b α g (sh L ℓ i a) (A := A₀ a) hcal hu (by
    intro X ht
    have hv := hx _ _ ht
    rw [hA] at hv
    obtain ⟨z,hz,ht,_⟩ := hv ht.1
    exact ⟨z,hz,ht⟩)
  choose v hv using hm
  refine ⟨v,fun a X ht => (hv a X ht).2,?_⟩
  intro a ha'
  obtain ⟨v',hv'⟩ := B.stage_screens h b ((reflectTime N M).trans α) g (sh L ℓ i a)
    (A := A₀ a) hcal hu (by
      intro X ht
      have hx' := hx _ _ ht
      rw [hA] at hx'
      obtain ⟨z,hz,_,ht⟩ := hx' ht.1
      exact ⟨z,hz,ht⟩)
  let ξ := Lane.next k (turn π)
  have hg := B.framed h hcal
  exact ⟨hf,e.length,B.stage_season h b α ha g _ _ ξ e.fine.pos (e.order a ha')
      hg hu hz e.start.rows (e.thin a ha') (hv a),
    _,_,B.stage_pair h b α ha g _ (v a) ξ v',
    B.stage_season h b _ ha g _ _ ξ⁻¹ e.fine.pos (e.order a ha') hg hu hz
      e.start.rows (e.thin a ha') hv'⟩

theorem make_rows (hcal : B.cal = h.book D) (hc : Climb ℓ g₀ u₀ z₀ L)
    (e : CircuitPlan ℓ M C S t₀ m₀ u₀ ε ζ rates loss copies)
    (hu : Sheet ℓ N M R b₀ k₀ j C S θ ε) (hz : ℓ.zoned L)
    (i : Axis) (hf : i₀.val = 1)
    (hA : A₀ = B.atStrip h b α g ℓ i hu) (hs : allStocked ℓ i A₀) :
    ∃ v, B.witnessed h b g ℓ i v A₀ ∧
      RowChain (B.course h b α ha g ℓ i v) ℓ A₀ (chartCount ℓ.b) C S t₀ m₀
        rates loss copies ζ i₀ := by
  obtain ⟨v,hv,hm⟩ := B.chart_pair h b α ha g hcal e hu hz i hf hA
  refine ⟨v,hv,hm,e.costs,e.rates_ok,e.quotas,e.pay,?_⟩
  intro a ha'
  have hd := e.quotas (a+1) ha'
  refine ⟨_,_,_,exchange_connect hd.width (fun _ => rfl) (i := i) ?_,
    exchange_depot hc (hs a ha'.le) (hs _ ha') e.amount hd.width hd.rate (e.room _ ha')⟩
  exact fun y => congrArg (Lane.join b) (congrArg (B.localName h π b)
    (offset_step i a (stepSize ℓ) y))

end Book
end Mott

