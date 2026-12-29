module

public import Sweep.LaneRank

/-! # Crossing an observed spatial cut during one physical strip -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott
set_option synthInstance.maxSize 512


variable {τ : Type} {L K p n m k l₀ d N M : ℕ}


namespace Book
variable [NeZero K] (B : Book (Fin (k+1) × τ) L K n m p d)
  (h : Weeks k l₀ m) {b f : Fin (k+1)} {l : Fin (m+1)}
  {i j : B.Mark} {π : Reel p n m} {t u : Stamp n m} {x y : Site L}
  {s : Port p n m} {a : Fin p}

variable [NeZero p] (hc : B.Framed h)


def Vigil (b : Fin (k+1)) (Q : Site L → Prop) :=
  ∀ x y, y ∈ (cubicGraph L).hood x →
    ¬(Q x ↔ Q y) → B.BlockSite h b x ∧ B.BlockSite h b y

variable {Q : Site L → Prop} (ha : B.Aligned π) (hq : B.Vigil h b Q)
include hc ha hq

theorem vigil_step (hn : ¬B.BlockSite h b (B.localAddr h π b a)) (hl : h.slot b t.1) :
    Q (B.chart.dest (markPort π t a)) ↔ Q (B.chart.site (markPort π t a)) := by
  by_contra he
  obtain ⟨hx,hy⟩ := hq _ _ (B.follows_edge (markPort π t a)) (mt Iff.symm he)
  exact hn (B.block_motion h hc ha hl hx hy (fun hh => he (by rw [hh])))

theorem vigil_port (hn : ¬B.BlockSite h b (B.localAddr h π b a)) (hl : h.slot b t.1) :
    Q (B.chart.site (markPort π t a)) ↔ Q (B.localAddr h π b a) := by
  refine interval_induction
    (A := fun u => Q (B.chart.site (markPort π u a)) ↔ Q (B.localAddr h π b a))
    (h.in_slot hl).1 Iff.rfl ?_
  intro u hu ht ih
  have he := (B.vigil_step h hc ha hq hn (t := u) (h.between hl hu ht.le)).trans ih
  rwa [← ha.follows,mark_step,ite_eq_right (serial_bound ht),Perm.one_apply] at he

theorem vigil_seam (a : Fin p) :
    Q (B.localAddr h π (finRotate _ b) (Lane.move (turn π) b a)) ↔ Q (B.localAddr h π b a) := by
  by_cases hx : B.BlockSite h b (B.localAddr h π b a)
  · rw [B.carry_regular h hc ha hx]
  rw [B.cross_cut h ha]
  have ht : h.slot b (h.last (n := n) b).1 := h.at_time _ _
  exact (B.vigil_step h hc ha hq hx ht).trans (B.vigil_port h hc ha hq hx ht)

theorem vigil_input (hg : B.group i = b) (hi : B.Input i s) :
    Q (B.localAddr h π b (past π s)) ↔ Q (B.chart.site s) := by
  by_cases hx : B.BlockSite h b (B.localAddr h π b (past π s))
  · rw [B.local_identify h hc ha hg hx hi (B.addr_local h hc hx)]
  have ht : h.slot b s.1.1 := by rw [(B.input_iff.mp hi).1,← hg]; exact B.start_slot h hc i
  have hw := B.vigil_port h hc ha hq hx (t := s.1) ht
  have he : markPort π s.1 (past π s) = s := by simp [markPort,past]
  rwa [he,iff_comm] at hw

theorem vigil_contact (hg : B.group i = b)
    (hn : ¬(Q (B.localAddr h π b (B.source π i)) ↔ Q (B.localAddr h π b (B.sink π i)))) :
    B.BlockSite h b (B.localAddr h π b (B.source π i)) ∧
    B.BlockSite h b (B.localAddr h π b (B.sink π i)) ∧
    B.localAddr h π b (B.sink π i) ∈ (cubicGraph L).hood (B.localAddr h π b (B.source π i)) := by
  have he : (B.path i).y ∈ (cubicGraph L).hood (B.path i).x := cubicGraph_edge i.val.2.1
  rw [source,sink,B.vigil_input h hc ha hq hg (.inl rfl),B.vigil_input h hc ha hq hg (.inr rfl),
    B.left_site,B.right_site] at hn
  obtain ⟨hx,hy⟩ := hq _ _ he hn
  rw [B.local_source_at h hc ha i hg hx,B.local_sink_at h hc ha i hg hy,
    B.name_local h hc π hx,B.name_local h hc π hy]
  exact ⟨hx,hy,he⟩

end Book
end Mott
