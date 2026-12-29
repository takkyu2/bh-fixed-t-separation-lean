module

public import Sweep.StripForce
public import Winding.CertGain

/-! # A regular interior row and its physical switch support -/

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

/-- One row in one time strip of the full periodic circuit. -/
structure Deck (B : Book (Fin (κ+1) × τ) L K n m p d) (N M l₀ : ℕ) where
  weeks : Weeks κ l₀ m
  band : Fin (κ+1)
  label : Stamp N M ≃ τ
  row : Fin (M+1)
  positive : row ≠ 0
  order : StripOrder B weeks label

variable {A : Deck B N M l₀}

def railOn (A : Deck B N M l₀) (a : Fin ((κ+1)*p)) :=
  univ.filter fun j => ∃ l : Fin (N+1), InputOf (D.service A.label) j ((A.row,l),a)

omit [NeZero L] in
theorem row_rail_short (A : Deck B N M l₀) (hv : OpenView (D.service A.label) f histo P)
    (hs : Slow (forwardList histo A.row) V) (hu : Interior u 2) :
    (D.railOn A (f u)).card ≤ V := by
  let S := univ.filter fun t : Fin (N+1) => meets (histo (A.row,t)) u
  have hs' : S.card ≤ V := by
    have he := hs u u _ (quiet_route (histo ∘ scanRow A.row) u)
    simpa only [S,Chime.toll,Function.comp_apply,show ∀ t, scanRow A.row t =
      ((A.row,t) : Stamp N M) from fun t => rfl,← sum_filter,sum_const,nsmul_eq_mul,mul_one,Nat.cast_id] using he
  suffices him : ((D.railOn A (f u)).image some) ⊆ S.image (fun l => P.get (A.row,l)) by
    rw [← card_image_of_injective _ (show Function.Injective (@some B.Mark) from fun _ _ h => Option.some.inj h)]
    exact (card_le_card him).trans (card_image_le.trans hs')
  intro b hb
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
  obtain ⟨l,hl⟩ := (mem_filter.mp hj).2
  have hg := (hv.gate _ _ hu _).mp hl
  exact mem_image.mpr ⟨l,mem_filter.mpr ⟨mem_univ _,hg.1⟩,hg.2⟩

def shortOn (A : Deck B N M l₀) (H V : ℕ) (s : Site L) :=
  univ.filter fun t => B.BlockSite A.weeks A.band t ∧ separation s t + 2 ≤ 16*H ∧ (D.railOn A (D.tagAt A.weeks A.band t)).card ≤ V

def linksOn (A : Deck B N M l₀) (H V : ℕ) (s : Site L) :=
  (D.shortOn A H V s).biUnion fun t => D.railOn A (D.tagAt A.weeks A.band t)

omit [NeZero L] in
theorem row_links_mem (ha : D.nearbyLabel A.weeks A.band H δ s a)
    (hc : (D.railOn A a).card ≤ V) (hi : InputOf (D.service A.label) j ((A.row,t₀),a)) :
    j ∈ D.linksOn A H V s := by
  obtain ⟨t,ht,_,rfl,hd⟩ := ha
  exact mem_biUnion.mpr ⟨t,mem_filter.mpr ⟨mem_univ _,ht,hd,hc⟩,
    mem_filter.mpr ⟨mem_univ _,t₀,hi⟩⟩

theorem row_short_size (A : Deck B N M l₀) (H V : ℕ) (s : Site L) :
    ((D.shortOn A H V s).card : ℝ) ≤ vicinityVolume H := by
  refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (nearby_le H s)
  intro t ht
  have hh := (mem_filter.mp ht).2.2.1
  exact mem_filter.mpr ⟨mem_univ _,by omega⟩

theorem row_links_size (A : Deck B N M l₀) (H V : ℕ) (s : Site L) :
    ((D.linksOn A H V s).card : ℝ) ≤ vicinityVolume H * V := by
  have hh : (D.linksOn A H V s).card ≤ (D.shortOn A H V s).card * V := by
    refine card_biUnion_le.trans ((sum_le_sum (g := fun _ => V)
      (fun t ht => (mem_filter.mp ht).2.2.2)).trans ?_)
    simp
  exact (Nat.cast_le.mpr hh).trans (by rw [Nat.cast_mul]; gcongr; exact D.row_short_size _ _ _ _)

omit [NeZero L] in
theorem link_slot (hj : j ∈ D.linksOn A H V s) :
    B.group j = A.band ∧ separation s (B.path j).y ≤ 16*H := by
  obtain ⟨t,ht,hi⟩ := mem_biUnion.mp hj
  obtain ⟨ht,hs,_⟩ := (mem_filter.mp ht).2
  obtain ⟨l,hi⟩ := (mem_filter.mp hi).2
  obtain ⟨hm,hv⟩ := D.at_gate hi (by rw [tagAt,Lane.view_join])
  refine ⟨congrArg Prod.fst hm,?_⟩
  rw [tagAt,Lane.view_join] at hv
  have hl : A.weeks.slot A.band (B.path j).a.1 := by
    rw [StripOrder.loc hm]; exact A.order.slot _ _
  have he := B.input_iff.mp hv
  rw [← B.launch_dest j he.1 he.2]
  exact (sep_triangle _ t _).trans ((Nat.add_le_add_left (D.near_exit A.order.frame ht hl) _).trans hs)

end Mott.Wind.Signal

