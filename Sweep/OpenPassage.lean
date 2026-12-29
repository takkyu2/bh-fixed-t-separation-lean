module

public import Sweep.OpenFrame

/-! # Interior transport with two endpoint rows excluded from the seam -/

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


theorem OpenFrame.usable (h : OpenFrame F ℓ Y P c G) (i : Fin (M+1)) (hi₀ : i ≠ 0) (ht : ℓ.trace G X)
    (hx : Deep H (36*ℓ.B) X x) : (F.lost Y P c i ℓ.B x).card ≤ 54*ℓ.K :=
  h.inspect.deleted' h.place (h.fit i hi₀)
    (fun _ hy => hx.safe ht.bottom _ (hy.mono (by omega)))

variable [Fintype ι] (I : Current Y F.machine P c)

theorem inner_passage (h : OpenFrame F ℓ Y P c G) (hh : 80*ℓ.B ≤ H) (i : Fin (M+1))
    (hi₀ : i ≠ 0) (hi₁ : finRotate (M+1) i ≠ 0) (hi₂ : i ≠ Fin.last M)
    (ht : ℓ.trace G X) (hx : X ∉ Y.starts.image F.box) :
    ∃ x y, Leg I ℓ G i X x y := by
  have hs := ℓ.speed
  have hr := ℓ.room
  obtain ⟨o,ho⟩ := interior_exists hh (by omega) X
  have hg := h.fit i hi₀ X ht.bottom
  obtain ⟨w,hw,_⟩ := hg.test
  let A := filmWord (F.time X) i w
  have ha : Slow (A.map Prod.fst) ℓ.B := by
    unfold A; rw [filmWord,realized_marks]; exact hg.sound.speed i
  have hi (x) (h' : x ∈ cluster ℓ.B o) : ∃ u, Interior u H ∧ venue H X u = x :=
    venue_at (ho.shift (cluster_near h') (d := 35*ℓ.B) (by omega)).mem hg.sound.pad
  let : NeZero (3*H) := ⟨by omega⟩
  choose! u hu hv using hi
  let g := fun x => venue H X (ride A (u x))
  have hin : Set.InjOn g (cluster ℓ.B o) := by
    intro x h' y h'' he
    exact (hv x h').symm.trans ((congrArg (venue H X)
      ((ride A).injective (venue_inj H X he))).trans (hv y h''))
  have hb : (F.lost Y P c i ℓ.B o).card + (F.lost Y P c (finRotate _ i) ℓ.B o).card <
      (cluster ℓ.B o).card := by
    rw [cluster_card]
    have := h.usable i hi₀ ht ho
    have := h.usable (finRotate _ i) hi₁ ht ho
    omega
  obtain ⟨x,hx',hx₁,hy₁⟩ := two_few hin hb
  have hn := cluster_near hx'
  have hn' : Near ℓ.B x (g x) := by
    have hj := Interior_near (X := X) (hu x hx') (slow_ride ha (u x)) (by omega)
    rw [hv x hx'] at hj
    exact hj
  have hd := ho.shift hn (d := 32*ℓ.B) (by omega)
  have hd' := ho.shift (hn.trans hn') (d := 32*ℓ.B) (by omega)
  have hx₂ : F.stays Y P c i x := by_contra fun hm => hx₁
    (mem_filter.mpr ⟨mem_ball.mpr (hn.mono (by omega)),hm⟩)
  have hy₂ : F.stays Y P c (finRotate _ i) (g x) := by_contra fun hm => hy₁
    (mem_filter.mpr ⟨mem_ball.mpr ((hn.trans hn').mono (by omega)),hm⟩)
  refine ⟨x,g x,hd.owner,hd'.owner,⟨by rwa [hd.owner],hd.safe ht.bottom,hx₂⟩,
    ⟨by rwa [hd'.owner],hd'.safe ht.bottom,hy₂⟩,?_⟩
  have he : F.mark (finRotate _ i) (g x) ∉ Y.starts := fun h' =>
    hx (mem_image.mpr ⟨_,h',(hg.sound.label hd'.mem _).2.2⟩)
  have ht' := inner_travel hg.sound.view hi₂ F.clock I h.cuts hw (hg.sound.speed i)
    ((hu x hx').mono (by omega)) he
  rw [bill,ite_eq_left (hg.sound.read_at hd.mem)]
  simp only [seats,Function.comp_apply,hv x hx'] at ht'
  exact ht'

variable {V : Finset Point}

theorem OpenFrame.leg_sum (h : OpenFrame F ℓ Y P c G) (i : Fin (M+1)) (hi₀ : i ≠ 0) (hi₁ : finRotate (M+1) i ≠ 0)
    (hi : ℓ.light 1 V id)
    {f g : Point → Point} (he : ∀ X ∈ V, Leg I ℓ G i X (f X) (g X))
    (hm : levelAt I ℓ G i ≤ levelAt I ℓ G (finRotate _ i)) :
    V.card * (levelAt I ℓ G (finRotate _ i) - levelAt I ℓ G i)^2 ≤
      travelFee ℓ * Y.starts.card := by
  have hf : ℓ.light 1 V (parent H ∘ f) := Sparse.congr hi fun X hx => (he X hx).1
  have hg : ℓ.light 1 V (parent H ∘ g) := Sparse.congr hi fun X hx => (he X hx).2.1
  have hu := h.deviation I hi₀ zero_le_one hf (fun X hx => (he X hx).2.2.1)
  have hv := h.deviation I hi₁ zero_le_one hg (fun X hx => (he X hx).2.2.2.1)
  have hin : Set.InjOn f V := by
    intro X hX y hy hxy
    rw [← (he X hX).1,hxy,(he y hy).1]
  have hd := bill_sum I i (V.image f)
  rw [sum_image hin] at hd
  have hh := sum_le_sum (s := V) fun X hx =>
    three_moves hm (mul_nonneg (flight_pos ℓ.B) (bill_pos I i (f X))) (he X hx).2.2.2.2
  rw [sum_const,nsmul_eq_mul,sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,
    ← mul_sum] at hh
  rw [mul_one] at hu hv
  unfold travelFee
  linarith only [hh,hu,hv,mul_le_mul_of_nonneg_left (hd.trans (one_row I i)) (flight_pos ℓ.B),
    mul_le_mul_of_nonneg_left (one_row I i) ℓ.nonneg,
    mul_le_mul_of_nonneg_left (one_row I (finRotate _ i)) ℓ.nonneg]

theorem OpenFrame.increment (h : OpenFrame F ℓ Y P c G) (hh : 80*ℓ.B ≤ H) (i : Fin (M+1))
    (hi₀ : i ≠ 0) (hi₁ : finRotate (M+1) i ≠ 0) (hi₂ : i ≠ Fin.last M)
    (hs : ℓ.light 1 U id) (hu : ∀ X ∈ U, ℓ.trace G X) (hd : 0 ≤ δ)
    (hc : (Y.starts.card:ℝ)*(travelFee ℓ + δ^2) < U.card*δ^2) :
    levelAt I ℓ G (finRotate _ i) - levelAt I ℓ G i ≤ δ := by
  let V := U \ Y.starts.image F.box
  have hn : (U.card:ℝ) ≤ V.card + (Y.starts.card:ℝ) := by
    have hc' : U ⊆ V ∪ Y.starts.image F.box := by
      intro X hx
      by_cases hv : X ∈ Y.starts.image F.box
      · exact mem_union_right _ hv
      exact mem_union_left _ (mem_sdiff.mpr ⟨hx,hv⟩)
    exact_mod_cast (card_le_card hc').trans
      ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))
  choose! f g hfg using fun X (hx : X ∈ V) =>
    inner_passage I h hh i hi₀ hi₁ hi₂ (hu X (mem_sdiff.mp hx).1) (mem_sdiff.mp hx).2
  by_contra! he
  have hm := h.leg_sum I i hi₀ hi₁ (Sparse.mono hs (show V ⊆ U from sdiff_subset)) hfg
    (by linarith only [he,hd])
  have h₁ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd he.le 2)
    (Nat.cast_nonneg (α := ℝ) V.card)
  linarith only [hc,mul_le_mul_of_nonneg_right hn (sq_nonneg δ),hm,h₁]

end Mott.Wind

