module

public import Sweep.LaneContacts

/-! # The return leg is determined by its physical rank even on the last row -/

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


theorem last_rank (ha : B.Aligned π) (i : B.Mark) :
    B.rank (carry π (B.left i) (B.path i).b) = (B.path i).k := by
  have hi : B.Input i (B.left i) := .inl rfl
  have he := (B.exit_rule ha.follows hi).2
  rw [ha.straight i _ hi,B.left_site] at he
  by_contra hn
  rw [ite_eq_right hn] at he
  exact (B.valid i).diff he

theorem left_mark (π : Reel p n m) (i : B.Mark) :
    markPort π (B.path i).a (B.source π i) = B.left i := by
  rw [source,← show (B.left i).1 = (B.path i).a from rfl]
  simp [past,markPort]; rfl

theorem return_mark (ha : B.Aligned π) (i : B.Mark)
    (ht : t = (B.path i).b) (hy : B.chart.site (markPort π t a) = (B.path i).y)
    (hr : B.rank (markPort π t a) = (B.path i).k) :
    a = B.source π i := by
  subst t
  have he := B.rank_unique (s := markPort π (B.path i).b a)
    (v := carry π (B.left i) (B.path i).b) rfl
    (hy.trans (B.between ha.follows (i := i) (.inl rfl) (B.last_inside i)).symm)
    (hr.trans (B.last_rank ha i).symm)
  rw [← B.left_mark π i,carry_mark] at he
  exact (offsetPerm π (B.path i).b).injective (congrArg Prod.snd he)

include hc

theorem origin_regular (ha : B.Aligned π) (i : B.Mark)
    (hi : B.group i = b) (hx : B.BlockSite h b (B.path i).x) (he : a = B.source π i) :
    B.BlockSite h b (B.localAddr h π b a) := by
  rw [he,B.local_source_at h hc ha i hi hx,B.name_local h hc π hx]
  exact hx

theorem block_motion (ha : B.Aligned π) (hl : h.slot b t.1)
    (hx : B.BlockSite h b (B.chart.site (markPort π t a)))
    (hy : B.BlockSite h b (B.chart.dest (markPort π t a)))
    (hn : B.chart.dest (markPort π t a) ≠ B.chart.site (markPort π t a)) :
    B.BlockSite h b (B.localAddr h π b a) := by
  let s := markPort π t a
  by_cases hu : ∃ i, B.Covers i t.1 (B.chart.site s)
  swap
  · exact (hn (B.idle_dest (B.block_quiet h hx hl (not_exists.mp hu)))).elim
  obtain ⟨i,hi⟩ := hu
  obtain ⟨h₁,h₂⟩ := B.frame_bounds h hc i hi
  have hb := h.single (show h.slot (B.group i) t.1 from ⟨h₁.le,h₂⟩) hl
  have hm := (B.column (s := s) rfl hi).2
  rw [Trip.sendTo] at hm
  split at hm
  next hh =>
    refine B.origin_regular h hc ha i hb (by rw [← hh.2.1]; exact hx) ?_
    have he : s = B.left i :=
      B.seat_unique hh.1 hh.2.1 (B.launch_one i (.inl rfl))
    rw [source,← he]
    exact ((offsetPerm π t).symm_apply_apply a).symm
  split at hm
  next hh =>
    exact B.origin_regular h hc ha i hb (by rw [← hm]; exact hy)
      (B.return_mark ha i hh.1 hh.2.1 hh.2.2)
  exact (hn hm).elim

end Book
end Mott
