module

public import Sweep.EndDepot

/-! # Selecting witnesses on either end of a strip -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott.Wind
set_option synthInstance.maxSize 512

open BoxGrid Chime
open scoped Fin.NatCast

variable {E : Type} {ι : Type} [DecidableEq ι] {p N M H B R W a d b K S : ℕ}
  {x y X Z : Point} {z v : Port p N M} {i : Fin (M+1)}
  {T E₀ P : Finset (Port p N M)} {c : Toss ι} {Y : Survey (Port p N M)}

open Atlas
variable {F : Atlas ι p N M H} {A : Point → Prop}
  {ℓ : Layout H} {G : ℕ → Point → Prop} {U : Finset Point}
  {C : ℕ} {ε q δ : ℝ}

variable {V : Finset Point} {f : Point → Point}
variable [Fintype ι]

variable {L g u Z₀ m k t : ℕ} {ζ η ρ : ℝ} {α : Fin p}
  {D₀ : Toss ι → Prop}

variable {F' : Atlas ι p N M H} {A' : Point → Prop} {φ : Point → Point}



variable {i₀ : Fin (M+1)}

abbrev EndPicks (U : Finset Point) (B : ℕ) := ↥U → Bool × Fin (B+1)

def waypoint (F : Atlas ι p N M H) (i₀ : Fin (M+1)) (f : Point → Point)
    (w : EndPicks U B) (X : ↥U) : Port p N M :=
  F.mark (endRow i₀ (w X).1) (fun i => f X.val i + (w X).2.val)

def waypoints (F : Atlas ι p N M H) (i₀ : Fin (M+1)) (f : Point → Point)
    (w : EndPicks U B) := univ.image (waypoint F i₀ f w)

omit [Fintype ι] in
theorem missing_picks (h : ∀ X ∈ U, missing F B i₀ z f X c) :
    ∃ w : EndPicks U B, ∀ v ∈ waypoints F i₀ f w, ¬(F.machine.run c).SameCycle z v := by
  have he (X : ↥U) : ∃ u : Bool × Fin (B+1),
      ¬(F.machine.run c).SameCycle z
        (F.mark (endRow i₀ u.1) (fun i => f X.val i + u.2.val)) := by
    have hn := h _ X.property
    unfold missing at hn
    push Not at hn
    obtain ⟨b,y,hy,hn⟩ := hn
    obtain ⟨u,_,rfl⟩ := mem_image.mp hy
    exact ⟨(b,u),hn⟩
  choose w hw using he
  refine ⟨w,?_⟩
  intro v hv
  obtain ⟨X,_,rfl⟩ := mem_image.mp hv
  exact hw X

theorem concentrated {W : Finset (Port p N M)} {i j : Fin (M+1)}
    (h : ∀ x ∈ W, x.1.1 = i ∨ x.1.1 = j) :
    ∃ T ⊆ W, W.card ≤ 2*T.card ∧ ∀ y ∈ T, ∀ z ∈ T, z.1.1 = y.1.1 := by
  let V := W.filter fun v => v.1.1 = i
  let U := W.filter fun v => ¬v.1.1 = i
  have ht : V.card + U.card = W.card := card_filter_add_card_filter_not _
  rcases le_total U.card V.card with he|he
  · exact ⟨V,filter_subset _ _,by omega,fun _ hy _ hz =>
      (mem_filter.mp hz).2.trans (mem_filter.mp hy).2.symm⟩
  have hj (x) (hx : x ∈ U) : x.1.1 = j := (h x (mem_filter.mp hx).1).resolve_left (mem_filter.mp hx).2
  exact ⟨U,filter_subset _ _,by omega,fun _ hy _ hz => (hj _ hz).trans (hj _ hy).symm⟩

theorem Connect.way_trial (h : Connect F F' ℓ A V f φ) (hu : U ⊆ V) (hm : U.card = ℓ.capacity)
    (hs : Matched F ℓ A C S ε i₀) (hc : Costs ℓ M C S ε)
    (w : EndPicks U ℓ.B) :
    ∃ T ⊆ waypoints F' i₀ f w, ℓ.capacity ≤ 2*T.card ∧ F.Trial ℓ (ℓ.useful A) T := by
  let g := waypoint F' i₀ f w
  have hf (X : ↥U) : F.Listed (g X) ∧ F.box (g X) = φ X.val := by
    have hi := hu X.property
    obtain ⟨x,hx,he⟩ := h.ports _ hi _ (mem_image.mpr ⟨(w X).2,mem_univ _,rfl⟩)
    have ha := congrArg Prod.snd he
    have he' : g X = F.mark (endRow i₀ (w X).1) x :=
      Prod.ext rfl ha
    rw [he']
    exact ((hs.forward.sound _ (h.chart _ hi)).label hx _).2
  have hi : Function.Injective (F.box ∘ g) := by
    intro X Y he
    simp only [Function.comp_apply,(hf _).2] at he
    exact Subtype.ext (h.inj (hu X.property) (hu Y.property) he)
  have hl (X) (_ : X ∈ U.image φ) :
      ((waypoints F' i₀ f w).filter fun z => F.box z = X).card ≤ ℓ.K := by
    refine le_trans (card_le_one.mpr ?_) ℓ.positive
    intro y hy z hz
    obtain ⟨hy,hy'⟩ := mem_filter.mp hy
    obtain ⟨hz,hz'⟩ := mem_filter.mp hz
    obtain ⟨Y,_,rfl⟩ := mem_image.mp hy
    obtain ⟨Z,_,rfl⟩ := mem_image.mp hz
    exact congrArg g (hi (hy'.trans hz'.symm))
  have hW : (waypoints F' i₀ f w).card = ℓ.capacity := by
    rw [waypoints,card_image_of_injective _ (Function.Injective.of_comp hi),
      card_univ,Fintype.card_coe,hm]
  have hw (v) (hv : v ∈ waypoints F' i₀ f w) : v.1.1 = i₀ ∨ v.1.1 = -i₀ := by
    obtain ⟨X,_,rfl⟩ := mem_image.mp hv
    change endRow i₀ (w X).1 = _ ∨ endRow i₀ (w X).1 = _
    unfold endRow; split <;> simp
  obtain ⟨T,ht,hn,he⟩ := concentrated hw
  rw [hW] at hn
  refine ⟨T,ht,hn,regroup (h.spread U hu hm) hc.spatial ?_
    (fun X hx => (card_le_card (filter_subset_filter _ ht)).trans (hl X hx))
    ?_ ?_ (fun y hy v hv _ => he _ hy _ hv)⟩
  · intro y hy
    obtain ⟨Y,_,rfl⟩ := mem_image.mp (ht hy)
    exact mem_image.mpr ⟨_,Y.property,(hf Y).2.symm⟩
  · intro y hy
    obtain ⟨Y,_,rfl⟩ := mem_image.mp (ht hy)
    exact (hf Y).1
  intro X hx
  obtain ⟨x,hx',rfl⟩ := mem_image.mp hx
  exact h.chart _ (hu hx')

theorem Connect.way_missed (h : Connect F F' ℓ A V f φ) (hu : U ⊆ V) (hm : U.card = ℓ.capacity)
    (hs : Matched F ℓ A C S ε i₀) (hc : Costs ℓ M C S ε)
    (hρ : ρ ∈ Set.Icc (0:ℝ) 1) (hr : ε ≤ ρ^4)
    (hp : F.InteriorAvoid ℓ (ℓ.useful A) ε P) (z : Port p N M) :
    (fair ι).law.event (fun c => belongs F z P c ∧ ∀ X ∈ U, missing F' ℓ.B i₀ z f X c) ≤
      ((2*((ℓ.B:ℝ)+1))*ρ)^ℓ.capacity := by
  let E (w : EndPicks U ℓ.B) (c : Toss ι) :=
    ∀ v ∈ waypoints F' i₀ f w, ¬Live (F.machine.run c) P v
  have he (w : EndPicks U ℓ.B) (_ : w ∈ univ) : (fair ι).law.event (E w) ≤ ρ^ℓ.capacity := by
    obtain ⟨T,hu',he,ht⟩ := h.way_trial hu hm hs hc w
    have hi : InStrip (waypoints F' i₀ f w) := by
      intro v hv
      obtain ⟨X,_,rfl⟩ := mem_image.mp hv
      exact endRow_ne hs.first (w X).1
    refine ((fair ι).law.event_mono (fun _ _ h' z hz => h' z (hu' hz))).trans <|
      (hp.event hc.positive.le ht (fun _ hz => hi _ (hu' hz))).trans
      ((pow_le_pow_left₀ hc.positive.le hr _).trans ?_)
    rw [← pow_mul]
    exact pow_le_pow_of_le_one hρ.1 hρ.2 (by omega)
  refine ((fair ι).law.event_union univ E ?_).trans ((sum_le_sum he).trans_eq ?_)
  · rintro c _ ⟨hb,hd⟩
    obtain ⟨w,hw⟩ := missing_picks hd
    refine ⟨w,mem_univ _,?_⟩
    rintro v hv ⟨x,hx,hh⟩
    apply hw v hv
    rw [← h.same]
    exact (hb x hx).trans hh
  rw [sum_const,nsmul_eq_mul,card_univ]
  simp only [EndPicks,Fintype.card_prod,Fintype.card_bool,Nat.cast_mul,Nat.cast_ofNat,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,hm,Nat.cast_pow,
    Nat.cast_add,Nat.cast_one,mul_pow]

end Mott.Wind

