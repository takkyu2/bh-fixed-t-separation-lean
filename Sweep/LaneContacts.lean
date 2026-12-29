module

public import Sweep.StripName

/-! # Identifying both participants by their names at the strip cut -/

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


include hc

theorem local_start_name (ha : B.Aligned π) (hi₀ : B.group i = b) (hx : B.BlockSite h b x) (hi : B.Ends i x) :
    markPort π (B.path i).a (B.localName h π b x) = B.atSeat (B.path i).a x :=
  B.seat_unique rfl ((B.holds h hc ha hx (t := (B.path i).a) (hi₀ ▸ B.start_slot h hc i)).1 (B.free_start hi)) (B.launch_one i hi)

theorem local_source_at (ha : B.Aligned π) (i : B.Mark) (hi₀ : B.group i = b) (hx : B.BlockSite h b (B.path i).x) :
    B.source π i = B.localName h π b (B.path i).x := by
  have he : markPort π (B.path i).a (B.localName h π b (B.path i).x) = B.left i :=
    B.local_start_name h hc ha hi₀ hx (.inl rfl)
  rw [source,← he]; simp [past,markPort]

theorem local_sink_at (ha : B.Aligned π) (i : B.Mark) (hi₀ : B.group i = b) (hx : B.BlockSite h b (B.path i).y) :
    B.sink π i = B.localName h π b (B.path i).y := by
  have he : markPort π (B.path i).a (B.localName h π b (B.path i).y) = B.right i :=
    B.local_start_name h hc ha hi₀ hx (.inr rfl)
  rw [sink,← he]; simp [past,markPort]

variable {v : Port p n m}


theorem local_identify (ha : B.Aligned π) (hi₀ : B.group i = b) (hx : B.BlockSite h b x) (hi : B.Input i s)
    (he : past π s = B.localName h π b x) : B.chart.site s = x := by
  have hport : markPort π s.1 (B.localName h π b x) = s := by
    rw [← he]; simp [past,markPort]
  have hl : h.slot b s.1.1 := by
    rw [(B.input_iff.mp hi).1,← hi₀]
    exact B.start_slot h hc i
  have ht := B.holds h hc ha hx (t := s.1) hl
  by_cases hf : B.Free s.1 x
  · exact (congrArg B.chart.site hport.symm).trans (ht.1 hf)
  unfold Free at hf; push Not at hf
  obtain ⟨j,hj,hb⟩ := hf
  have hu := ht.2 j hj hb
  have hv : B.Input j (markPort π (B.path j).a (B.localName h π b x)) :=
    B.input_iff.mpr ⟨rfl,by rw [hu]; exact hj⟩
  have hw := B.between ha.follows hv hb
  rw [carry_mark,hport] at hw
  have hh := B.exclusive (B.input_cell hi) (B.covers_of_serial j hb.1.le hb.2 (.inr hw))
  subst j
  have ht := (B.input_iff.mp hi).1
  rw [ht] at hb
  exact (lt_irrefl _ hb.1).elim

theorem local_source_iff (ha : B.Aligned π) (hi₀ : B.group i = b) (hx : B.BlockSite h b x) :
    B.source π i = B.localName h π b x ↔ (B.path i).x = x := by
  refine ⟨fun he => (B.left_site _).symm.trans
    (B.local_identify h hc ha hi₀ hx (i := i) (.inl rfl) he),?_⟩
  intro he; subst x; exact B.local_source_at h hc ha _ hi₀ hx

theorem local_sink_iff (ha : B.Aligned π) (hi₀ : B.group i = b) (hx : B.BlockSite h b x) :
    B.sink π i = B.localName h π b x ↔ (B.path i).y = x := by
  refine ⟨fun he => (B.right_site _).symm.trans
    (B.local_identify h hc ha hi₀ hx (i := i) (.inr rfl) he),?_⟩
  intro he; subst x; exact B.local_sink_at h hc ha _ hi₀ hx


omit hc in
theorem cross_cut (ha : B.Aligned π) (b : Fin (k+1)) (a : Fin p) :
    B.localAddr h π (finRotate _ b) (Lane.move (turn π) b a) =
      B.chart.dest (markPort π (h.last b) a) := by
  rw [localAddr,← h.relabel,ha.follows]

theorem carry_regular (ha : B.Aligned π) (hx : B.BlockSite h b (B.localAddr h π b a)) :
    B.localAddr h π (finRotate _ b) (Lane.move (turn π) b a) = B.localAddr h π b a := by
  rw [B.cross_cut h ha]
  have ht : h.slot b (h.last (n := n) b).1 := h.at_time _ _
  have he := B.block_dest h ha hx (t := h.last b) ht (B.holds h hc ha hx ht)
    (by rw [h.rotate]; exact B.free_cut h hc _ _)
  rwa [← B.addr_local h hc hx] at he

end Book
end Mott
