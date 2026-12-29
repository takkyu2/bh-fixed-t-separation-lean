module

public import Sweep.DoubleAvoid
public import Mott.Physical

/-! # Anchoring particle names on a prefix of the untruncated physical film -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott
set_option synthInstance.maxSize 512

variable {E U Ω : Type} {n m k L : ℕ}

variable {τ : Type} {p d K : ℕ} [NeZero K]

namespace Book
variable (B : Book τ L K n m p d) {x y : Site L} {t u : Stamp n m}
  {l : Fin (m+1)} {π : Reel p n m}

variable [NeZero p] {i j : B.Mark} {s : Port p n m}



def _root_.Mott.Calendar.inside (D : Calendar τ m d) (l : Fin (m+1)) :=
  l = 0 ∨ ∃ t, l ≤ D.layer t

def PriorSite (x : Site L) := ∀ l, Calendar.inside B.cal l →
  (l,x) ∈ support B.z → ∃ i, B.Covers i l x

omit [NeZero p] in
theorem prior_quiet (h : B.PriorSite x) (hl : Calendar.inside B.cal t.1) (hv : ∀ i, ¬ B.Covers i t.1 x) :
    atTime B.z t x = idle x := by
  apply vacant_row
  intro hx
  obtain ⟨i,hi⟩ := h _ hl hx
  exact hv i hi

omit [NeZero p] in
theorem prior_quiet_zero (h : B.PriorSite x) :
    atTime B.z (0,0) x = idle x := by
  apply B.prior_quiet h (.inl rfl)
  intro i hi
  exact B.start i (le_antisymm hi.1 (Fin.zero_le _))

omit [NeZero p] in
theorem prior_regular_count (h : B.PriorSite x) : input (atTime B.z (0,0)) x = 1 := by
  rw [input,B.prior_quiet_zero h]; rfl

theorem prior_name_site (h : B.PriorSite x) :
    B.chart.site ((0,0),B.name x) = x :=
  B.seat_site (show 0 < input (atTime B.z (0,0)) x by rw [B.prior_regular_count h]; decide)

theorem prior_name_inj (hx : B.PriorSite x) (hy : B.PriorSite y) (he : B.name x = B.name y) :
    x = y := by rw [← B.prior_name_site hx,he,B.prior_name_site hy]

theorem prior_stable_dest (ha : B.Aligned π) (hx : B.PriorSite x)
    (hl : Calendar.inside B.cal t.1) (ht : B.Stable π x t) (hf : B.Free (tick n m t) x) :
    B.chart.dest (markPort π t (B.name x)) = x := by
  by_cases h : B.Free t x
  · have hs := ht.1 h
    by_cases he : ∃ i, B.Covers i t.1 x
    · obtain ⟨i,hi⟩ := he
      have hn : t ≠ (B.path i).a := by
        intro he; subst t
        exact hf i hi.2.2 (((B.path i).inside_tick _).mpr ⟨le_rfl,B.later i⟩)
      have hn' : t ≠ (B.path i).b := by
        intro he; subst t
        exact h i hi.2.2 (B.last_inside i)
      rw [(B.column hs hi).2]
      simp [markPort,Trip.sendTo,hn,hn']
    exact B.idle_dest (s := markPort π t (B.name x))
      (by rw [hs]; exact B.prior_quiet hx hl (not_exists.mp he)) |>.trans hs
  unfold Free at h
  push Not at h
  obtain ⟨i,hi,hb⟩ := h
  have he : t = (B.path i).b := by
    apply serial_injective
    refine le_antisymm hb.2 (not_lt.mp ?_)
    exact fun hh => hf i hi (((B.path i).inside_tick t).mpr ⟨hb.1.le,hh⟩)
  have hs := ht.2 i hi hb
  have hu : B.Input i (markPort π (B.path i).a (B.name x)) :=
    B.input_iff.mpr ⟨rfl,by rw [hs]; exact hi⟩
  have hh := ha.straight _ _ hu
  rw [exitAt,carry_mark,hs] at hh
  rwa [he]

theorem prior_stable (ha : B.Aligned π) (hx : B.PriorSite x) (t : Stamp n m) :
    Calendar.inside B.cal t.1 → B.Stable π x t := by
  refine tick_induction (A := fun u => Calendar.inside B.cal u.1 → B.Stable π x u) ?_ ?_ t
  · intro _; exact ⟨fun _ => by rw [mark_zero]; exact B.prior_name_site hx,
      fun i hi hb => (B.free_zero x i hi hb).elim⟩
  intro u hu ih hh
  have hlu : Calendar.inside B.cal u.1 := by
    have hu' : u.1 ≤ (tick n m u).1 := layer_le_of_serial (by rw [serial_tick hu]; omega)
    rcases hh with h|⟨z,hz⟩
    · exact .inl (le_antisymm (hu'.trans_eq h) (Fin.zero_le _))
    exact .inr ⟨z,hu'.trans hz⟩
  specialize ih hlu
  constructor
  · intro hf
    have he := ha.follows (markPort π u (B.name x))
    rw [mark_step,ite_eq_right hu,Perm.one_apply] at he
    exact he.trans (B.prior_stable_dest ha hx hlu ih hf)
  intro i hi hb
  obtain ⟨h₁,h₂⟩ := ((B.path i).inside_tick u).mp hb
  rcases eq_or_lt_of_le h₁ with h|h
  · have he := serial_injective h
    subst u; exact ih.1 (B.free_start hi)
  exact ih.2 i hi ⟨h,h₂.le⟩

theorem prior_start_name (ha : B.Aligned π) (hx : B.PriorSite x) (hi : B.Ends i x) :
    markPort π (B.path i).a (B.name x) = B.atSeat (B.path i).a x :=
  B.seat_unique rfl ((B.prior_stable ha hx _ (.inr ⟨i.val.1,le_rfl⟩)).1 (B.free_start hi)) (B.launch_one i hi)

theorem prior_source_at (ha : B.Aligned π) (i : B.Mark) (hx : B.PriorSite (B.path i).x) :
    B.source π i = B.name (B.path i).x := by
  have he : markPort π (B.path i).a (B.name (B.path i).x) = B.left i :=
    B.prior_start_name ha hx (.inl rfl)
  rw [source,← he]; simp [past,markPort]

theorem prior_sink_at (ha : B.Aligned π) (i : B.Mark) (hx : B.PriorSite (B.path i).y) :
    B.sink π i = B.name (B.path i).y := by
  have he : markPort π (B.path i).a (B.name (B.path i).y) = B.right i :=
    B.prior_start_name ha hx (.inr rfl)
  rw [sink,← he]; simp [past,markPort]

variable {v : Port p n m}


theorem prior_identify (ha : B.Aligned π) (hx : B.PriorSite x) (hi : B.Input i s)
    (he : past π s = B.name x) : B.chart.site s = x := by
  have hport : markPort π s.1 (B.name x) = s := by
    rw [← he]; simp [past,markPort]
  have hl : Calendar.inside B.cal s.1.1 := by
    rw [(B.input_iff.mp hi).1]
    exact .inr ⟨i.val.1,le_rfl⟩
  by_cases h : B.Free s.1 x
  · exact (congrArg B.chart.site hport.symm).trans ((B.prior_stable ha hx _ hl).1 h)
  unfold Free at h; push Not at h
  obtain ⟨j,hj,hb⟩ := h
  have hu := (B.prior_stable ha hx _ hl).2 j hj hb
  have hv : B.Input j (markPort π (B.path j).a (B.name x)) :=
    B.input_iff.mpr ⟨rfl,by rw [hu]; exact hj⟩
  have hw := B.between ha.follows hv hb
  rw [carry_mark,hport] at hw
  have hh := B.exclusive (B.input_cell hi) (B.covers_of_serial j hb.1.le hb.2 (.inr hw))
  subst j
  have ht := (B.input_iff.mp hi).1
  rw [ht] at hb
  exact (lt_irrefl _ hb.1).elim

theorem prior_source_iff (ha : B.Aligned π) (hx : B.PriorSite x) :
    B.source π i = B.name x ↔ (B.path i).x = x := by
  refine ⟨fun he => (B.left_site _).symm.trans
    (B.prior_identify ha hx (i := i) (.inl rfl) he),?_⟩
  intro h; subst x; exact B.prior_source_at ha _ hx

theorem prior_sink_iff (ha : B.Aligned π) (hx : B.PriorSite x) :
    B.sink π i = B.name x ↔ (B.path i).y = x := by
  refine ⟨fun he => (B.right_site _).symm.trans
    (B.prior_identify ha hx (i := i) (.inr rfl) he),?_⟩
  intro h; subst x; exact B.prior_sink_at ha _ hx

end Book
end Mott

