module

public import Sweep.PinPublic
public import Winding.GateMeet

/-! # An extra circuit can be retained exactly when it touches a live one -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Wind.Resolvent
set_option synthInstance.maxSize 512

variable {α : Type} [Fintype α] {f g : Perm α} {x y z a b : α}
  {B P C : Finset α} {q d : α → ℝ}

variable {ι : Type} [Fintype ι] [DecidableEq ι] (D : Switches ι α)
  {i : ι} {c : Toss ι}


theorem dark_off (h : C ∈ dark f P) : Disjoint (mesh f P) C := by
  refine disjoint_left.mpr fun z hz ht => ?_
  have hu : z ∈ (mesh f P ∪ C) \ mesh f P := by rw [restored_set h]; exact ht
  exact (Finset.mem_sdiff.mp hu).2 hz

theorem attach (hs : FlipAt f g x y) (hx : x ∈ mesh f P) (hy : y ∉ mesh f P) :
    mesh g P = mesh f P ∪ loop f y := by
  have hn : ¬ f.SameCycle x y := fun h => hy (covers hx h)
  obtain ⟨p,hp,hx'⟩ := mem_mesh.mp hx
  have hpx : p ∈ loop g x := by
    rw [loop_join hs hn]; exact mem_union_left _ (mem_loop.mpr hx'.symm)
  have lx : Live g P x := ⟨_,hp,(mem_loop.mp hpx).symm⟩
  have ly : Live g P y := ⟨_,hp,(mem_loop.mp hpx).symm.trans (join_flip hs hn)⟩
  rw [← add_one]
  ext z
  rw [mem_mesh,mem_mesh]
  constructor
  · exact fun h => hs.symm.live_mono ((mem_mesh.mp hx).mono (subset_insert _ _))
      ⟨y,mem_insert_self _ _,.rfl⟩ (h.mono (subset_insert _ _))
  intro h
  obtain ⟨i,hi,he⟩ := hs.live_mono (lx.mono (subset_insert y P)) (ly.mono (subset_insert _ _)) h
  rcases mem_insert.mp hi with rfl|hi
  · exact mem_mesh.mp (covers (mem_mesh.mpr ly) he)
  exact ⟨_,hi,he⟩

omit [Fintype ι] in
theorem meets_restore (h : C ∈ dark (D.run c) P)
    (hi : Probe.Meets D i (mesh (D.run c) P) C) :
    mesh (D.run (Probe.turn i c)) P = mesh (D.run c) P ∪ C := by
  rcases hi with ⟨hl,hr⟩|⟨hr,hl⟩
  · rw [attach (Probe.turn_at D i c) hl (fun he => disjoint_left.mp (dark_off h) he hr),
      identify (mem_filter.mp h).1 hr]
  rw [attach (Probe.turn_at D i c).swap hr (fun he => disjoint_left.mp (dark_off h) he hl),
    identify (mem_filter.mp h).1 hl]

omit [Fintype ι] in
theorem cross (hb : D.Built) {d : Toss ι}
    (hx : x ∈ mesh (D.run c) P) (h : D.run d x ∈ C) (hc : C ∈ dark (D.run c) P) :
    ∃ i, Probe.Meets D i (mesh (D.run c) P) C := by
  have hi := (mem_filter.mp hc).1
  have hn : D.run c x ∉ C := fun he =>
    disjoint_left.mp (dark_off hc) hx ((loop_closed hi x).mp he)
  by_cases hu : ∃ i, x = D.left i ∨ x = D.right i
  · obtain ⟨i,hx'⟩ := hu
    obtain ⟨y,z,hg⟩ := hb.pair i
    refine ⟨i,?_⟩
    rcases hx' with rfl|rfl
    · refine .inl ⟨hx,(loop_closed hi _).mp ?_⟩
      rw [hg.left] at hn h
      rw [hg.right]
      split_ifs at * <;> first | exact h | contradiction
    refine .inr ⟨hx,(loop_closed hi _).mp ?_⟩
    rw [hg.right] at hn h
    rw [hg.left]
    split_ifs at * <;> first | exact h | contradiction
  rw [hb.other x (fun i he => hu ⟨i,.inl he⟩) (fun i he => hu ⟨i,.inr he⟩) d c] at h
  contradiction

omit [Fintype ι] in
theorem feasible (hb : D.Built) (h : C ∈ dark (D.run c) P) :
    (∃ d, mesh (D.run d) P = mesh (D.run c) P ∪ C) ↔
      ∃ i, Probe.Meets D i (mesh (D.run c) P) C := by
  refine ⟨?_,fun ⟨i,hi⟩ => ⟨_,meets_restore D h hi⟩⟩
  rintro ⟨d,hd⟩
  by_contra hn
  have hi : mesh (D.run d) P ⊆ mesh (D.run c) P := by
    intro x hx
    obtain ⟨p,hp,he⟩ := mem_mesh.mp hx
    refine follow (A := fun y => y ∈ mesh (D.run c) P) (marked _ _ hp) he ?_
    intro z hz
    have hu : z ∈ mesh (D.run d) P := by rw [hd]; exact mem_union_left _ hz
    have hv := (closed (P := P) (f := D.run d) rfl z).mpr hu
    rw [hd] at hv
    exact (mem_union.mp hv).resolve_right fun he => hn (cross D hb hz he h)
  rw [hd] at hi
  exact (restore h).1 (Subset.antisymm subset_union_left hi)

end Mott.Wind.Resolvent
