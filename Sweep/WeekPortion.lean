module

public import Sweep.Plant

/-! # Restricting the full clock and its histories to a specified time interval -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott
set_option synthInstance.maxSize 512


variable {τ : Type} {L K p n m k l₀ d N M : ℕ}


namespace Weeks

variable (h : Weeks k l₀ m) (A : Calendar (Fin (k+1) × τ) m d)
  (D : Calendar τ l₀ d) (b : Fin (k+1))

def portion (A : Calendar (Fin (k+1) × τ) m d) (b : Fin (k+1)) : Calendar τ m d where
  layer := ⟨fun t => A.layer (b,t),fun _ _ he => congrArg Prod.snd (A.layer.injective he)⟩
  start _ := A.start _
  room _ := A.room _

def sectionLayers := univ.filter (h.slot b)

theorem section_size : (h.sectionLayers b).card ≤ l₀+1 := by
  refine le_trans (card_le_card (t := univ.image (h.time b)) ?_) (card_image_le.trans_eq (by simp))
  intro l hl
  obtain ⟨h₁,h₂⟩ := (mem_filter.mp hl).2
  rw [Nat.succ_mul] at h₂
  refine mem_image.mpr ⟨⟨l.val-b.val*(l₀+1),by omega⟩,mem_univ _,Fin.ext ?_⟩
  rw [val]
  exact Nat.add_sub_of_le h₁

variable [Fintype τ]

theorem skipped :
    ((h.sectionLayers b) \ (portion (h.book D) b).layers).card ≤ (D.layersᶜ).card := by
  have hs : (portion (h.book D) b).layers ⊆ h.sectionLayers b := by
    intro j hj
    obtain ⟨i,rfl⟩ := (portion (h.book D) b).mem_layers.mp hj
    exact mem_filter.mpr ⟨mem_univ _,h.at_time b (D.layer i)⟩
  rw [card_sdiff_of_subset hs,card_compl,Calendar.layers_card,D.layers_card,Fintype.card_fin]
  exact Nat.sub_le_sub_right (h.section_size b) _

variable [NeZero K]

def part (X : Finset (Site L)) (z : Film (Site L) K n m) :=
  ∃ y ∈ X, ∃ l, h.slot b l ∧ (l,y) ∈ support z

def pass (hk : 2 ≤ K) (hL : 3 ≤ L) (X : Finset (Site L)) (test : Calendar.Clock τ X → Prop)
    (U : Finset (Film (Site L) K n m)) :=
  ((portion A b).grid hk hL n X).accepts test (U.filter (h.part b X))

omit [Fintype τ] in
theorem launch_at (hc : A = h.book D) (t) : h.slot b (A.layer (b,t)) := by
  rw [hc]; exact h.at_time b (D.layer t)

omit [Fintype τ] in
theorem bell_part (hc : A = h.book D) (hk : 2 ≤ K) (hL : 3 ≤ L)
    {X : Finset (Site L)} {t : τ} {e : ↥(touches X)} {u : Detail n d} :
    h.part b X (((portion A b).grid hk hL n X).build t e u) := by
  have hl := layer_le_of_serial (bell_later e.val (A.room (b,t)) u).le
  have hh : A.layer (b,t) ∈ Icc (A.layer (b,t)) (bell e.val (A.layer (b,t)) u).b.1 :=
    mem_Icc.mpr ⟨le_rfl,hl⟩
  have hs : support (((portion A b).grid hk hL n X).build t e u) = _ :=
    ring_support hk hL e.val (A.room (b,t)) u
  rcases mem_touches.mp e.property with he|he
  · exact ⟨src e.val,he,A.layer (b,t),h.launch_at A D b hc t,hs.symm ▸
      mem_product.mpr ⟨hh,mem_insert_self _ _⟩⟩
  exact ⟨dst e.val,he,A.layer (b,t),h.launch_at A D b hc t,hs.symm ▸
    mem_product.mpr ⟨hh,mem_insert_of_mem (mem_singleton_self _)⟩⟩

end Weeks
end Mott
