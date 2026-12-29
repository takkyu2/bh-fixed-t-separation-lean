module

public import Sweep.Deck

/-! # A local query records each interior input and both exits of its gates -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott.Wind.Signal
set_option synthInstance.maxSize 512

open BoxGrid Chime Atlas

variable {L H R n m p d N M κ l₀ : ℕ} [NeZero L]
  {X Y x y : Point} {i : Axis} {s t δ : Site L} {ℓ : Layout H}
  {τ : Type} {K : ℕ} [NeZero K] [NeZero p] [Fintype τ] [DecidableEq τ]
  {B : Book (Fin (κ+1) × τ) L K n m p d} {j : B.Mark} {b : Fin (κ+1)}
  {v w v' : Port p n m} {l l' : Stamp n m} {a a' : Fin ((κ+1)*p)}
  {α : Stamp N M ≃ τ} {h k : Stamp N M} {E : Weeks κ l₀ m}
  {t₀ : Fin (N+1)} {i₀ : Fin (M+1)}

variable (D : Signal B)

variable {T V k₀ a₀ : ℕ} {f : Site T → Fin ((κ+1)*p)} {u q : Site T} {word : List (Ringing T)}
  {histo : Stamp N M → Chime T} {P : Picker B.Mark (Stamp N M)} {ρ : ℝ}

variable {A : Deck B N M l₀}

def keyOn (A : Deck B N M l₀) (H V : ℕ) (s : Site L) :=
  ((D.shortOn A H V s).image (fun t => markPort D.π (onset B A.label A.band (A.row,0))
    (B.localName A.weeks D.π A.band t))) ∪
    ((D.linksOn A H V s).image (fun j => D.net.run (fun _ => false) (D.net.left j)) ∪
     (D.linksOn A H V s).image (fun j => D.net.run (fun _ => false) (D.net.right j)))

theorem row_key_size (A : Deck B N M l₀) (H V : ℕ) (s : Site L) :
    ((D.keyOn A H V s).card : ℝ) ≤ keyCost H V := by
  have hn : (D.keyOn A H V s).card ≤ (D.shortOn A H V s).card +
      ((D.linksOn A H V s).card + (D.linksOn A H V s).card) :=
    (card_union_le _ _).trans (Nat.add_le_add card_image_le
      ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)))
  refine (Nat.cast_le.mpr hn).trans ?_
  push_cast
  unfold keyCost
  linarith [D.row_short_size A H V s,D.row_links_size A H V s]

omit [NeZero L] in
theorem row_key_output (hj : j ∈ D.linksOn A H V s) (hi : B.Input j v) :
    D.path v ∈ D.keyOn A H V s := by
  apply mem_union_right
  have he := Probe.inputs D.net (B.contacts.built _) j D.c (fun _ => false)
  change v = D.net.left j ∨ v = D.net.right j at hi
  rcases hi with rfl|rfl
  · rcases he with he|he
    · exact mem_union_left _ (mem_image.mpr ⟨j,hj,he.1.symm⟩)
    exact mem_union_right _ (mem_image.mpr ⟨j,hj,he.1.symm⟩)
  rcases he with he|he
  · exact mem_union_right _ (mem_image.mpr ⟨j,hj,he.2.symm⟩)
  exact mem_union_left _ (mem_image.mpr ⟨j,hj,he.2.symm⟩)

def retainsOn (A : Deck B N M l₀) (H V : ℕ) (s : Site L) :=
  D.keeps (D.wire ∩ D.keyOn A H V s)

omit [NeZero L] in
theorem row_retains_self (A : Deck B N M l₀) (H V : ℕ) (s : Site L) :
    D.retainsOn A H V s (D.c,D.root) := inter_subset_left

omit [NeZero L] in
theorem row_retain_active (ha : D.nearbyLabel A.weeks A.band H δ s a) (hc : (D.railOn A a).card ≤ V)
    (hh : D.placed A.label A.band (A.row,0) a) (ω : Test B) (hw : D.retainsOn A H V s ω) :
    (D.repin ω).placed A.label A.band (A.row,0) a := by
  apply hw
  refine mem_inter.mpr ⟨hh,mem_union_left _ ?_⟩
  obtain ⟨t,ht,_,rfl,hd⟩ := ha
  exact mem_image.mpr ⟨t,mem_filter.mpr ⟨mem_univ _,ht,hd,hc⟩,by rw [tagAt,Lane.view_join]; rfl⟩

end Mott.Wind.Signal

