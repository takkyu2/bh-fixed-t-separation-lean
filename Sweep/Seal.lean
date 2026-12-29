module

public import Sweep.SilentArc

/-! # Reusing every unexposed row after pinning a first exit -/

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



variable {Y' : Survey (Port p N M)}

variable {P₀ : Finset (Port p N M)}

structure TransferAt (F : Atlas ι p N M H) (c : Toss ι) (Y Y' : Survey (Port p N M))
    (P P₀ : Finset (Port p N M)) : Prop where
  row : Y.row = N
  cuts : OnCuts Y.starts
  seed : Y.starts = Y'.starts
  more : P₀ ⊆ P
  points : OnCuts P
  keep : ∀ {v}, Kept Y' (F.machine.run c) P₀ v → Kept Y (F.machine.run c) P v

structure FreeTransfer (F : Atlas ι p N M H) (c : Toss ι) (Y Y' : Survey (Port p N M))
    (P P₀ : Finset (Port p N M)) : Prop where
  row : Y.row = N
  cuts : OnCuts Y.starts
  more : P₀ ⊆ P
  points : OnCuts P
  keep : ∀ {v}, Kept Y' (F.machine.run c) P₀ v → Kept Y (F.machine.run c) P v

namespace FreeTransfer
variable (r : F.FreeTransfer c Y Y' P P₀) (h : F.OpenInspect B K Y') (hr : Room H B K Y')
  (ha : ∀ X, A X → F.OpenRow B K a P₀ c i X)
include r h hr ha

theorem deleted (hx : Safe H (8*B) A x) :
    (F.lost Y P c i B x).card ≤ 54*K := by
  refine (card_le_card ?_).trans (h.deleted' hr ha hx)
  intro y hy
  obtain ⟨hy,hn⟩ := mem_filter.mp hy
  exact mem_filter.mpr ⟨hy,fun he => hn (r.keep he)⟩

variable [Fintype ι] (I : Current Y F.machine P c) (hp : OnCuts P)
include hp

theorem pair (hx : Safe H (12*B) A x) (hy : Near (B/3) x y)
    (hk : F.stays Y P c i x) (hk' : F.stays Y P c i y)
    (d : ℝ) (hd : 0 ≤ d)
    (he : ∀ z, Near (8*B) x z → F.stays Y P c i z → F.bill I i z ≤ d) :
    (F.value I i x - F.value I i y)^2 ≤ travelCost B a * d := by
  have hg := hr.gap
  have hs := hr.speed
  let X := parent H x
  have ht := ha X hx.center
  let _ : NeZero (3*H) := ⟨by omega⟩
  obtain ⟨u,hu,hux⟩ := venue_at ((mem_tiles (by omega : 0 < H)).mpr
    (rfl : parent H x = X)) ht.sound.pad
  obtain ⟨v,hvy,hv⟩ := venue_near hu (X := X) (y := y) (R := B/3) (by rwa [hux]) (by omega)
  have hm (w) (hw : separation u w ≤ 8*B) : Near (8*B) x (venue H X w) :=
    hux ▸ Interior_near (X := X) hu hw (by omega)
  let V := univ.filter fun w => venue H X w ∈ F.lost Y P c i B x
  have hv' : V.card+2 ≤ tolerance K := by
    have hq : V.card ≤ (F.lost Y P c i B x).card :=
      card_le_card_of_injOn (venue H X) (fun _ h' => (mem_filter.mp h').2) (venue_inj H X).injOn
    exact Nat.add_le_add_right (hq.trans (r.deleted h hr ha
      (fun _ h' => hx _ (h'.mono (by omega))))) 2
  have hℓ (w) (hw : separation u w ≤ 8*B) :
      w ∈ V ↔ ¬ Kept Y (F.machine.run c) P (cut N i,F.seats X w) := by
    simp only [V,lost,mem_filter,mem_univ,true_and,mem_ball,hm w hw]
    rfl
  have hd' (w) (hw : separation u w ≤ 8*B)
      (hl : Kept Y (F.machine.run c) P (cut N i,F.seats X w)) :
      I.debit (cut N i,F.seats X w) ≤ d := by
    have hi := he _ (hm w hw) hl
    have hh : F.home (F.name (venue H X w)) = venue H X w :=
      ht.sound.read _ (hu.shift (by omega))
    rw [bill,ite_eq_left hh] at hi
    exact hi
  have h₁ : F.stays Y P c i (venue H X u) := hux.symm ▸ hk
  have h₂ : F.stays Y P c i (venue H X v) := hvy.symm ▸ hk'
  have hc := ht.sound.view.local_bound F.clock I hp r.row r.cuts
    (ht.sound.speed i) ht.test (hu.mono (by omega)) (q := v) (by omega)
    h₁ h₂ hv' hℓ hd hd'
  change (F.value I i (venue H X u) - F.value I i (venue H X v))^2 ≤ _ at hc
  rwa [hux,hvy] at hc

theorem terrain : Terrain H B A (F.stays Y P c i) (F.value I i) (F.bill I i) (travelCost B a) :=
  ⟨hr.speed,hr.gap,travelCost_nonneg _ _,bill_pos _ _,fun _ hx =>
    survivor (r.deleted h hr ha (fun _ h' => hx _ (h'.mono (by omega)))) hr.tolerance,
    fun _ _ hx hy => r.pair h hr ha I hp hx hy⟩


end FreeTransfer

namespace TransferAt
variable (r : F.TransferAt c Y Y' P P₀) (h : F.OpenInspect B K Y') (hr : Room H B K Y')
  (ha : ∀ X, A X → F.OpenRow B K a P₀ c i X)
include r h hr ha

variable [Fintype ι] (I : Current Y F.machine P c) (hp : OnCuts P)
include hp

theorem terrain : Terrain H B A (F.stays Y P c i) (F.value I i) (F.bill I i) (travelCost B a) :=
  FreeTransfer.terrain ⟨r.row,r.cuts,r.more,r.points,r.keep⟩ h hr ha I hp

end TransferAt
end Atlas
end Mott
