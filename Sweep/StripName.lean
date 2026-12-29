module

public import Sweep.Framed

/-! # Stability of the strip name during an aligned exchange -/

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


omit [NeZero p] in
theorem block_quiet (hx : B.BlockSite h b x) (hl : h.slot b t.1) (hv : ∀ i, ¬ B.Covers i t.1 x) :
    atTime B.z t x = idle x := by
  apply vacant_row
  intro hu
  obtain ⟨i,hi⟩ := hx _ hl hu
  exact hv i hi

def Holds (π : Reel p n m) (b : Fin (k+1)) (x : Site L) (t : Stamp n m) :=
  (B.Free t x → B.chart.site (markPort π t (B.localName h π b x)) = x) ∧
  ∀ i, B.Ends i x → (B.path i).inside t →
    B.chart.site (markPort π (B.path i).a (B.localName h π b x)) = x

theorem block_dest (ha : B.Aligned π) (hx : B.BlockSite h b x)
    (hl : h.slot b t.1) (ht : B.Holds h π b x t) (hf : B.Free (tick n m t) x) :
    B.chart.dest (markPort π t (B.localName h π b x)) = x := by
  by_cases hfree : B.Free t x
  · have hs := ht.1 hfree
    by_cases he : ∃ i, B.Covers i t.1 x
    · obtain ⟨i,hi⟩ := he
      have hn : t ≠ (B.path i).a := by
        intro he; subst t
        exact hf i hi.2.2 (((B.path i).inside_tick _).mpr ⟨le_rfl,B.later i⟩)
      have hn' : t ≠ (B.path i).b := by
        intro he; subst t
        exact hfree i hi.2.2 (B.last_inside i)
      rw [(B.column hs hi).2]
      simp [markPort,Trip.sendTo,hn,hn']
    exact B.idle_dest (s := markPort π t (B.localName h π b x))
      (by rw [hs]; exact B.block_quiet h hx hl (not_exists.mp he)) |>.trans hs
  unfold Free at hfree
  push Not at hfree
  obtain ⟨i,hi,hb⟩ := hfree
  have he : t = (B.path i).b := by
    apply serial_injective
    refine le_antisymm hb.2 (not_lt.mp ?_)
    exact fun hh => hf i hi (((B.path i).inside_tick t).mpr ⟨hb.1.le,hh⟩)
  have hs := ht.2 i hi hb
  have hu : B.Input i (markPort π (B.path i).a (B.localName h π b x)) :=
    B.input_iff.mpr ⟨rfl,by rw [hs]; exact hi⟩
  have hh := ha.straight _ _ hu
  rw [exitAt,carry_mark,hs] at hh
  rwa [he]


include hc

theorem name_local (π : Reel p n m) (hx : B.BlockSite h b x) :
    B.localAddr h π b (B.localName h π b x) = x := by
  rw [localAddr,localName,markPort,apply_symm_apply]
  exact B.seat_site (by rw [B.cut_count h hc hx]; decide)

theorem local_injective (hx : B.BlockSite h b x) (hy : B.BlockSite h b y)
    (he : B.localName h π b x = B.localName h π b y) : x = y := by
  rw [← B.name_local h hc π hx,he,B.name_local h hc π hy]

theorem addr_local (hx : B.BlockSite h b (B.localAddr h π b a)) :
    a = B.localName h π b (B.localAddr h π b a) := by
  apply (offsetPerm π (h.cut (n := n) b)).injective
  rw [localName,apply_symm_apply]
  exact congrArg Prod.snd (B.seat_unique (s := markPort π (h.cut b) a) rfl rfl (B.cut_count h hc hx))

theorem holds (ha : B.Aligned π) (hx : B.BlockSite h b x) (ht : h.slot b t.1) :
    B.Holds h π b x t := by
  refine interval_induction (A := B.Holds h π b x) (h.in_slot ht).1
    ⟨fun _ => B.name_local h hc π hx,fun i hi hb => (B.free_cut h hc _ _ i hi hb).elim⟩ ?_
  intro u h₁ h₂ ih
  have hu := serial_bound h₂
  constructor
  · intro hf
    have he := ha.follows (markPort π u (B.localName h π b x))
    rw [mark_step,ite_eq_right hu,Perm.one_apply] at he
    exact he.trans (B.block_dest h ha hx (h.between ht h₁ h₂.le) ih hf)
  intro i hi hb
  obtain ⟨h₁,h₂⟩ := ((B.path i).inside_tick u).mp hb
  rcases eq_or_lt_of_le h₁ with h₁|h₁
  · have he := serial_injective h₁
    subst u; exact ih.1 (B.free_start hi)
  exact ih.2 i hi ⟨h₁,h₂.le⟩

end Book
end Mott
