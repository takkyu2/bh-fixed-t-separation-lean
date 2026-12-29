module

public import Sweep.StackPeak

/-! # Joint energy estimate for a finite stack of time strips -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott
set_option synthInstance.maxSize 512

variable {E U Ω : Type} {n m k L : ℕ}

open BoxGrid Chime
open scoped Fin.NatCast
variable {ι : Type} [DecidableEq ι] {p N M H B R W a d b K S : ℕ}
  {x y X Z : Point} {z v : Port p N M} {i : Fin (M+1)}
  {T E₀ P : Finset (Port p N M)} {c : Toss ι} {Y : Survey (Port p N M)}

namespace Atlas
variable {F : Atlas ι p N M H} {A : Point → Prop}

variable {ℓ : Layout H} {G : ℕ → Point → Prop} {U : Finset Point}

variable {C : ℕ}



variable {κ : Type} {j : κ} {D : Switches ι (Port p N M)}
  {A₀ : κ → Point → Prop} {ε δ q : ℝ}


namespace Stack
variable {B₀ : Stack ι κ p N M H}
variable (ht : B₀.Trials ℓ A₀ T) (ha : ∀ j X, A₀ j X → (B₀.atlas j).OpenSound ℓ.B X)
  (hl : Late C S T) (hr : RangeOK ℓ C S M)
  [Fintype ι] (I : Current (B₀.survey ℓ C S T) B₀.machine P c)
  {V : Finset (Port p N M)} {graphs : κ → Toss ι → ℕ → Point → Prop}


def passes (B₀ : Stack ι κ p N M H) (ℓ : Layout H) (C S : ℕ)
    (P T : Finset (Port p N M)) (graphs : κ → Toss ι → ℕ → Point → Prop)
    (z : Port p N M) :=
  let j := B₀.tag z.2
  (B₀.atlas j).strip_passes ℓ C S P (B₀.take T j) (graphs j) z



theorem restrict_high (hD : D = F.machine) (J : Current Y D P c)
    {Y' : Survey (Port p N M)} (h : F.OpenGround ℓ Y' P c G) (r : F.Restrict Y Y')
    {tag : Fin p → κ} (hj : ∀ x, tag (F.name x) = j)
    {V : Finset E} {f : E → Point} {d : ℝ} {w : E → ℝ}
    (hd : 0 ≤ d) (hs : ℓ.light d V f) (hn : (V.card:ℝ) ≤ d*ℓ.capacity)
    (hw : ∀ v ∈ V, 0 ≤ w v)
    (hf : ∀ I : Current Y F.machine P c, HEq J I → ∀ v ∈ V,
      S ≤ (openRows ℓ I G (f v) (w v)).card) :
    S * (∑ v ∈ V, w v ^ 2) ≤ ℓ.cost * d * ∑ i, partDebit J tag j i := by
  subst D
  exact h.part_high J r hj hd hs hn hw (hf J (HEq.refl J))

include ht ha hl hr

theorem Trials.branch
    (j : κ) (hs : V ⊆ B₀.take T j) (w : Port p N M) (hw : w ∈ V)
    (hn : ∀ v ∈ V, 0 < I.inflow v ∧
      (B₀.atlas j).strip_passes ℓ C S P (B₀.take T j) (graphs j) v c) :
    S * (∑ z ∈ V, I.inflow z ^ 2) ≤
      ℓ.cost * ℓ.K * ∑ i, partDebit I B₀.tag j i := by
  have hc : (V.card:ℝ) ≤ ℓ.K * (ℓ.capacity:ℝ) := by exact_mod_cast (card_le_card hs).trans (ht j).count
  have hg := (hn w hw).2.1
  refine restrict_high (F := B₀.atlas j) (w := I.inflow) (f := (B₀.atlas j).box)
    (tag := B₀.tag) (j := j) rfl I hg (ht.restrict ha hl hr j) (B₀.assign j)
    (Nat.cast_nonneg _) (Sparse.mono (ht j).light hs) hc (fun _ _ => (I.in_unit _).1) ?_
  intro J hJ z hz
  change Current (B₀.survey ℓ C S T) B₀.machine P c at J
  obtain rfl := eq_of_heq hJ
  exact ht.many ha hl hr I (hs hz) (hn z hz).1 (hn z hz).2.2.1 (hn z hz).2.2.2

theorem Trials.charge (hv : V ⊆ T)
    (he : ∀ v ∈ V, 0 < I.inflow v ∧ B₀.passes ℓ C S P T graphs v c) (j : κ) :
    S * (∑ z ∈ B₀.take V j, I.inflow z ^ 2) ≤
      ℓ.cost * ℓ.K * ∑ i, partDebit I B₀.tag j i := by
  rcases eq_empty_or_nonempty (B₀.take V j) with hw|⟨w,hw⟩
  · rw [hw,sum_empty,mul_zero]
    exact mul_nonneg (mul_nonneg ℓ.nonneg (Nat.cast_nonneg _))
      (sum_nonneg fun i _ => part_pos I B₀.tag j i)
  have hs : B₀.take V j ⊆ B₀.take T j := filter_subset_filter _ hv
  refine ht.branch ha hl hr I j hs w hw (graphs := graphs) ?_
  intro v h
  obtain ⟨h',h''⟩ := mem_filter.mp h
  have h₁ := he v h'
  dsimp only [passes] at h₁
  rw [h''] at h₁
  exact h₁

variable [Fintype κ]

theorem Trials.bill (hv : V ⊆ T) (hv' : V.Nonempty)
    (he : ∀ v ∈ V, 0 < I.inflow v ∧ B₀.passes ℓ C S P T graphs v c) :
    S * (∑ z ∈ V, I.inflow z ^ 2) ≤ ℓ.cost * ℓ.K * (2*T.card) := by
  obtain ⟨w,_⟩ := hv'
  rw [← B₀.combine (fun z => I.inflow z ^ 2),mul_sum]
  refine le_trans (sum_le_sum (fun j _ => ht.charge ha hl hr I hv he j)) ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (part_sum (F := B₀.atlas (B₀.tag w.2)) I B₀.tag)
    (mul_nonneg ℓ.nonneg (by positivity))

theorem Trials.paid (bad : Port p N M → Prop)
    (hg : ∀ z ∈ T, ¬bad z → B₀.passes ℓ C S P T graphs z c)
    (hq : 0 < q) (hs : 0 < S) (hd : 2*(ℓ.cost*ℓ.K) ≤ S*q^2) :
    ∑ z ∈ T, I.inflow z ≤ q*T.card + ∑ z ∈ T, flag (bad z) := by
  apply pay_exceptions bad I.in_unit
  let V := T.filter fun v => ¬bad v ∧ 0 < I.inflow v
  have hv' : V ⊆ T := filter_subset _ _
  change (∑ z ∈ V, I.inflow z) ≤ _
  rcases eq_empty_or_nonempty V with he|he
  · rw [he,sum_empty]; positivity
  refine pay_average hv' hq hs hd (ht.bill ha hl hr I hv' he (graphs := graphs) ?_)
  intro z hz
  exact ⟨(mem_filter.mp hz).2.2,hg z (mem_filter.mp hz).1 (mem_filter.mp hz).2.1⟩

theorem Trials.returns (hp : T ⊆ P) (hq : 0 < q) (hs : 0 < S)
    (hd : 2*(ℓ.cost*ℓ.K) ≤ S*q^2)
    (hg : ∀ z ∈ T, (fair ι).law.event (fun c => ¬B₀.passes ℓ C S P T graphs z c) ≤ δ) :
    ∑ z ∈ T, (fair ι).law.event (fun c => nextPin (B₀.machine.run c) P z ∈ T) ≤
      T.card * (q+δ) := by
  let Y := B₀.survey ℓ C S T
  apply B₀.machine.mean_bound (fair _) (B₀.machine.expose P (Y.asked B₀.machine)) hp
    (fun z c => ¬B₀.passes ℓ C S P T graphs z c) hg
  intro c
  exact ht.paid ha hl hr (Y.current B₀.clock.toBuilt hp c) _ (graphs := graphs) (fun _ _ h => by_contra h) hq hs hd

end Stack
end Atlas
end Mott
