module

public import Sweep.DoubleAvoid

/-! # Restricting a simultaneous survey to the names of one strip -/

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

structure Restrict (F : Atlas ι p N M H) (Y Y' : Survey (Port p N M)) : Prop where
  row : Y.row = N
  limit : Y.limit = Y'.limit
  cuts : OnCuts Y.starts
  pin : ∀ i x, F.mark i x ∈ Y.starts → F.mark i x ∈ Y'.starts
  lock : ∀ c i x, Y.locked (F.machine.run c) (F.mark i x) →
    Y'.locked (F.machine.run c) (F.mark i x)

namespace Restrict
variable (r : F.Restrict Y Y') (h : F.OpenInspect B K Y') (hr : Room H B K Y')
  (ha : ∀ X, A X → F.OpenRow B K a P c i X)
include r h hr ha

theorem deleted (hx : Safe H (8*B) A x) :
    (F.lost Y P c i B x).card ≤ 54*K := by
  refine (card_le_card ?_).trans (h.deleted' hr ha hx)
  intro y hy
  obtain ⟨hy,hn⟩ := mem_filter.mp hy
  exact mem_filter.mpr ⟨hy,fun he => hn ⟨he.1,fun hl => he.2 (r.lock c i y hl)⟩⟩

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


end Restrict

variable {κ : Type} [Fintype ι] {D : Switches ι (Port p N M)}

def partDebit (I : Current Y D P c) (tag : Fin p → κ) (j : κ) (i : Fin (M+1)) :=
  ∑ u ∈ univ.filter (fun u => tag u = j), I.debit (cut N i,u)

theorem part_pos (I : Current Y D P c) (tag : Fin p → κ) (j : κ) (i : Fin (M+1)) :
    0 ≤ partDebit I tag j i := sum_nonneg fun _ _ => I.debit_nonneg _

theorem part_sum [Fintype κ] (I : Current Y F.machine P c) (tag : Fin p → κ) :
    ∑ j, ∑ i, partDebit I tag j i ≤ 2*(Y.starts.card:ℝ) := by
  rw [sum_comm]
  refine le_trans (sum_le_sum (fun i _ => le_of_eq ?_)) (total_rows I)
  exact sum_fiberwise_of_maps_to (s := univ) (t := (univ : Finset κ))
    (fun a _ => mem_univ (tag a)) (fun u => I.debit (cut N i,u))

theorem part_bill (I : Current Y F.machine P c) {tag : Fin p → κ} {j : κ}
    (hj : ∀ x, tag (F.name x) = j) (i : Fin (M+1)) (U : Finset Point) :
    ∑ x ∈ U, F.bill I i x ≤ partDebit I tag j i := by
  unfold bill partDebit
  rw [← sum_filter]
  let V := U.filter fun x => F.home (F.name x) = x
  have hin : Set.InjOn F.name V := by
    intro x hx y hy he
    exact (mem_filter.mp hx).2.symm.trans ((congrArg F.home he).trans (mem_filter.mp hy).2)
  have hs : V.image F.name ⊆ univ.filter (fun u => tag u = j) := by
    intro y hy
    obtain ⟨x,_,rfl⟩ := mem_image.mp hy
    exact mem_filter.mpr ⟨mem_univ _,hj _⟩
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs
    (f := fun u => I.debit (cut N i,u)) (fun _ _ _ => I.debit_nonneg _))
  rw [sum_image hin]; exact le_rfl

end Atlas
end Mott
