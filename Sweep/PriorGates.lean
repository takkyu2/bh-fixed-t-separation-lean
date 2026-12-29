module

public import Sweep.PriorShows

/-! # Switch gates with an unrestricted closing permutation -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott
set_option synthInstance.maxSize 512

variable {E U Ω : Type} {n m k L : ℕ}

variable {τ : Type} {p d K : ℕ} [NeZero K]

variable {T J R b k₀ j a N M : ℕ} {θ : ℝ} [NeZero L] [NeZero T]
namespace Book
variable (B : Book τ L K n m p d) {F : Frame T L} {x : τ → Chime T}

open Chime
variable (α : Stamp N M ≃ τ) {i : B.Mark} {t : Stamp N M} {u : Site T}

theorem prior_reads_iff (H : B.PriorShows F x) :
    (B.scanner α F).get t = some i ↔ B.watches F i ∧ B.trial i = α t := by
  simp only [scanner]
  split
  next h =>
    rw [Option.some.injEq]
    refine ⟨fun he => he ▸ h.choose_spec,fun hi => ?_⟩
    exact B.prior_watches_unique H h.choose_spec.1 hi.1 (h.choose_spec.2.trans hi.2.symm)
  next h => exact iff_of_false (by simp) fun hi => h ⟨i,hi⟩

theorem prior_sees_iff (H : B.PriorShows F x) :
    (B.scanner α F).sees i ↔ B.watches F i := by
  exact ⟨fun ⟨_,ht⟩ => ((B.prior_reads_iff α H).mp ht).1,
    fun hi => ⟨α.symm (B.trial i),(B.prior_reads_iff α H).mpr ⟨hi,(α.apply_symm_apply _).symm⟩⟩⟩

theorem prior_read_edge (H : B.PriorShows F x) (he : (B.scanner α F).get t = some i) :
    ∃ e, x (α t) = some e ∧ F.loc (src e) = (B.path i).x ∧
      F.loc (dst e) = (B.path i).y := by
  obtain ⟨hw,ht⟩ := (B.prior_reads_iff α H).mp he
  let f : ↥(touches F.window) := ⟨_,hw⟩
  exact ⟨F.lens f,(H.2 _ f).mpr ⟨i,ht,rfl⟩,F.lens_src f,F.lens_dst f⟩

theorem prior_read_hit (H : B.PriorShows F x) (hu : Interior u 1) (hm : meets (x (α t)) u) :
    ∃ i, (B.scanner α F).get t = some i := by
  cases he : x (α t) with
  | none => rw [he] at hm; contradiction
  | some e =>
    rw [he,meets] at hm
    obtain ⟨f,hf⟩ := F.lens_surj (e := e) (by rcases hm with h|h; exact .inl (h.symm ▸ hu); exact .inr (h.symm ▸ hu))
    obtain ⟨i,ht,hi⟩ := (H.2 _ f).mp (by rw [hf,he])
    exact ⟨i,(B.prior_reads_iff α H).mpr ⟨by rw [watches,hi]; exact f.property,ht⟩⟩

theorem prior_read_meets (H : B.PriorShows F x) (he : (B.scanner α F).get t = some i) :
    meets (x (α t)) u ↔ (B.path i).x = F.loc u ∨ (B.path i).y = F.loc u := by
  obtain ⟨e,hh,h₁,h₂⟩ := B.prior_read_edge α H he
  rw [hh,meets,← h₁,← h₂,F.injective.eq_iff,F.injective.eq_iff]


theorem prior_disjoint_seen {G : Frame T L} {y : τ → Chime T}
    (hf : B.PriorShows F x) (hg : B.PriorShows G y) (h : far R F.window G.window)
    (hr : 1 ≤ R) (i : B.Mark) (hi : (B.scanner α F).sees i) :
    ¬(B.scanner α G).sees i :=
  fun hj => h.not_shared hr ((B.prior_sees_iff α hf).mp hi) ((B.prior_sees_iff α hg).mp hj)

variable [NeZero p] [DecidableEq τ] {π : Reel p n m}

omit [DecidableEq τ] in
theorem prior_left_iff (ha : B.Aligned π) (H : B.PriorShows F x) (hu : Interior u 1) :
    (B.boardStage α ha.follows).left i = (t,B.label F u) ↔
      B.trial i = α t ∧ (B.path i).x = F.loc u := by
  change (α.symm (B.trial i),B.source π i) = (t,B.name (F.loc u)) ↔ _
  rw [Prod.mk.injEq,α.symm_apply_eq,B.prior_source_iff ha (H.1 _ (F.at_window hu))]

omit [DecidableEq τ] in
theorem prior_right_iff (ha : B.Aligned π) (H : B.PriorShows F x) (hu : Interior u 1) :
    (B.boardStage α ha.follows).right i = (t,B.label F u) ↔
      B.trial i = α t ∧ (B.path i).y = F.loc u := by
  change (α.symm (B.trial i),B.sink π i) = (t,B.name (F.loc u)) ↔ _
  rw [Prod.mk.injEq,α.symm_apply_eq,B.prior_sink_iff ha (H.1 _ (F.at_window hu))]

theorem prior_gate_iff (ha : B.Aligned π) (H : B.PriorShows F x) (hu : Interior u 1) :
    InputOf (B.switchboard α ha.follows) i (t,B.label F u) ↔
      meets (x (α t)) u ∧ (B.scanner α F).get t = some i := by
  let A := B.boardStage α ha.follows
  change A.left i = (t,B.label F u) ∨ A.right i = (t,B.label F u) ↔ _
  rw [B.prior_left_iff α ha H hu,B.prior_right_iff α ha H hu,← and_or_left]
  constructor
  · rintro ⟨ht,hh⟩
    have hw : B.watches F i := mem_touches.mpr
      (by rcases hh with h|h
          · exact .inl (show (B.path i).x ∈ F.window by rw [h]; exact F.at_window hu)
          exact .inr (show (B.path i).y ∈ F.window by rw [h]; exact F.at_window hu))
    have hr := (B.prior_reads_iff α H).mpr ⟨hw,ht⟩
    exact ⟨(B.prior_read_meets α H hr).mpr hh,hr⟩
  rintro ⟨hm,hr⟩
  exact ⟨((B.prior_reads_iff α H).mp hr).2,(B.prior_read_meets α H hr).mp hm⟩

theorem prior_flip_rule (ha : B.Aligned π) (H : B.PriorShows F x) (hu : Interior u 2)
    (c : Toss B.Mark) {v : Bool} (hv : (B.scanner α F).Reads t c v) :
    (B.boardStage α ha.follows).flip c (t,B.label F u) =
      (t,B.label F (act (x (α t)) v u)) := by
  have hu' := hu.mono (show 1 ≤ 2 by decide)
  by_cases hm : meets (x (α t)) u
  · obtain ⟨i,hi⟩ := B.prior_read_hit α H hu' hm
    have ht := ((B.prior_reads_iff α H).mp hi).2
    obtain ⟨e,he,h₁,h₂⟩ := B.prior_read_edge α H hi
    rw [he,meets] at hm
    have hn : Interior (act (some e) true u) 1 := hu.shift (by
      have hh := moved (some e) true u
      simp only [toll] at hh
      split at hh <;> omega)
    rw [he]
    rcases hm with h|h
    · subst u
      simp only [act,ite_true,exchange,swap_apply_left] at hn
      have hl := (B.prior_left_iff α ha H hu').mpr ⟨ht,h₁.symm⟩
      have hr := (B.prior_right_iff α ha H hn).mpr ⟨ht,h₂.symm⟩
      rw [← hl,Pairs.flip_left,hl,hr,hv i hi]
      cases v <;> simp [act,exchange]
    subst u
    simp only [act,ite_true,exchange,swap_apply_right] at hn
    have hl := (B.prior_left_iff α ha H hn).mpr ⟨ht,h₁.symm⟩
    have hr := (B.prior_right_iff α ha H hu').mpr ⟨ht,h₂.symm⟩
    rw [← hr,Pairs.flip_right,hl,hr,hv i hi]
    cases v <;> simp [act,exchange]
  rw [Chime.stay hm]
  have hn (i : B.Mark) : ¬InputOf (B.switchboard α ha.follows) i (t,B.label F u) :=
    fun h => hm ((B.prior_gate_iff α ha H hu').mp h).1
  exact Pairs.flip_other _ _ _ (fun i hi => hn i (.inl hi.symm))
    (fun i hi => hn i (.inr hi.symm))

theorem prior_view (ξ : Wiring p) (ha : B.Aligned π) (H : B.PriorShows F x) :
    OpenView ((B.boardStage α ha.follows).machine ξ) (B.label F) (x ∘ α) (B.scanner α F) := by
  refine ⟨?_,fun _ _ hu _ => B.prior_gate_iff α ha H (hu.mono (by decide)),
    fun _ _ hu => B.prior_read_hit α H (hu.mono (by decide)),?_⟩
  · intro u v hu hv he
    exact F.injective (B.prior_name_inj (H.1 _ (F.at_window hu)) (H.1 _ (F.at_window hv)) he)
  intro t u hu c v hv ht
  change dial (seamOnly N M ξ) ((B.boardStage α ha.follows).flip c _) = _
  rw [B.prior_flip_rule α ha H hu c hv]
  change (tick N M t,seamOnly N M ξ t.1 t.2 _) = _
  rw [seamOnly,ite_eq_right ht,Perm.one_apply]
  rfl

end Book
end Mott

