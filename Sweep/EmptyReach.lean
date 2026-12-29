module

public import Sweep.FarHit

/-! # High paths for currents after deleting the observed return arc -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott
set_option synthInstance.maxSize 512

variable {ι α : Type} [DecidableEq ι] [Fintype ι]
  {D : Switches ι α} {c : Toss ι} {Y : Survey α} {P : Finset α} {z v w : α}

namespace Current
variable (I : Current Y D P c)
include I

theorem high_path [Fintype α] (hp : 0 < I.inflow z) :
    ∃ k ∈ Y.starts, D.High P I.outflow (I.inflow z) z k := by
  let u := I.outflow
  let v := I.inflow
  let G := D.High P u (v z) z
  let A := univ.filter G
  have ha (k : α) : k ∈ A ↔ G k := by simp [A]
  have hne : A.Nonempty := by
    obtain ⟨b,hb'⟩ := (D.run c).surjective z
    have hh := I.climb b
    rw [hb'] at hh
    rcases hh with h|⟨e,hc,_,hv⟩
    · exact ⟨b,(ha _).mpr (.last h.ge ⟨c,hb'⟩)⟩
    exact ⟨e,(ha _).mpr (.last hv.le hc)⟩
  obtain ⟨k,hk,hmax⟩ := exists_max_image A u hne
  have hg := (ha k).mp hk
  have hpos : 0 < u k := hp.trans_le hg.le
  obtain ⟨p,hp'⟩ := (I.occupied hpos).arc
  have hstep (b : α) (hn : D.run c b ∉ P)
      (hg : G (D.run c b)) (he : u k = u (D.run c b)) : G b ∧ u k = u b := by
    have hd := I.climb b
    rw [I.relay hn] at hd
    rcases hd with h|⟨e,hc,_,hh⟩
    · exact ⟨.step (hg.le.trans_eq h.symm) ⟨c,rfl⟩ hn hg,he.trans h.symm⟩
    have hl : G e := .step (hg.le.trans hh.le) hc hn hg
    exact (hh.not_ge ((hmax e ((ha _).mpr hl)).trans_eq he)).elim
  have back {w : α} (hw : Arc (D.run c) P p w) (hh : G w) (he : u k = u w) :
      G p ∧ u k = u p := by
    induction hw with
    | start => exact ⟨hh,he⟩
    | @pass b h hn ih => exact (hstep b hn hh he).elim ih
  obtain ⟨hg',he⟩ := back hp' hg rfl
  refine ⟨p,?_,hg'⟩
  by_contra hn
  have hu : u p = 0 := by rw [show u p = flag (p ∈ Y.starts) from I.pin hp'.mem,flag_zero hn]
  exact hpos.ne' (he.trans hu)

end Current
end Mott

