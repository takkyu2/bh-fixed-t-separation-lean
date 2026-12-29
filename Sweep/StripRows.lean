module

public import Sweep.Earlier
public import Mott.Avoidance

/-! # Sampling current at interior cuts of the strip -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott
set_option synthInstance.maxSize 512

variable {E U Ω : Type} {n m k L : ℕ}

open BoxGrid Chime
open scoped Fin.NatCast
variable {ι : Type} [DecidableEq ι] {p N M H B R W a d b K S : ℕ}
  {x y X Z : Point} {z v : Port p N M} {i : Fin (M+1)}
  {T E₀ P : Finset (Port p N M)} {c : Toss ι} {Y : Survey (Port p N M)}

namespace Atlas
variable {F : Atlas ι p N M H} {A : Point → Prop}


structure OpenSound (F : Atlas ι p N M H) (B : ℕ) (X : Point) : Prop where
  pad : Padded H X
  speed : ∀ i, Slow (forwardList (F.time X) i) B
  view : OpenView F.machine (F.seats X) (F.time X) (F.pick X)
  read : ∀ u, Interior u 1 → F.home (F.seats X u) = venue H X u

namespace OpenSound
variable (h : F.OpenSound B X)
include h

theorem read_at (hx : x ∈ tiles H X) : F.home (F.name x) = x := by
  obtain ⟨u,hu,rfl⟩ := venue_at hx h.pad
  exact h.read u (hu.mono (side_positive_of_mem hx))
where
  side_positive_of_mem {x : Point} (hx : x ∈ tiles H X) : 1 ≤ H := by
    have := cube_mem.mp hx 0; omega

theorem label (hx : x ∈ tiles H X) (i : Fin (M+1)) :
    F.loc (F.mark i x) = x ∧ F.Listed (F.mark i x) ∧ F.box (F.mark i x) = X := by
  have hl : F.loc (F.mark i x) = x := h.read_at hx
  exact ⟨hl,by rw [Listed,hl]; rfl,by rw [box,hl]; exact (deep_zero.mpr hx).owner⟩

theorem center (hz : F.Listed z) (hb : F.box z = X) (hh : 0 < H) :
    ∃ u, Interior u H ∧ venue H X u = F.loc z ∧ z = (cut N z.1.1,F.seats X u) := by
  obtain ⟨u,hu,he⟩ := venue_at ((mem_tiles hh).mpr hb) h.pad
  exact ⟨u,hu,he,by rw [seats,Function.comp_apply,he]; exact hz⟩

end OpenSound
structure OpenInspect (F : Atlas ι p N M H) (B K : ℕ) (Y : Survey (Port p N M)) : Prop where
  row : Y.row = N
  short : Y.limit < M+1
  range : Y.limit*B+3 ≤ H
  cuts : OnCuts Y.starts
  observed : 0 < Y.limit → ∀ z ∈ Y.starts, F.Listed z ∧ F.OpenSound B (F.box z) ∧ Y.limit ≤ z.1.1.val
  load : ∀ X, (Y.starts.filter fun z => F.box z = X).card ≤ K

theorem OpenSound.reverse (h : F.OpenSound B (F.box z)) (hz : F.Listed z)
    (hi : W ≤ z.1.1.val) (hw : W*B+3 ≤ H) (hn : n ≤ W*(N+1)) (c : Toss ι) :
    Near (W*B) (F.loc z) (F.loc (back (F.machine.run c) z n)) := by
  obtain ⟨u,hu,he,he'⟩ := h.center hz rfl (by omega)
  obtain ⟨v,hv,hd⟩ := h.view.locate hi h.speed (hu.mono hw)
    (back (F.machine.run c) z) he' (fun l => ⟨c,apply_back _ _ _⟩) hn
  rw [← he,hv,loc,h.read v (hu.shift (by omega))]
  exact Interior_near hu hd (by omega)

namespace OpenInspect
variable (h : F.OpenInspect B K Y)
include h

theorem limit (c : Toss ι) (z : Port p N M) :
    Y.length (F.machine.run c) z ≤ Y.limit*(N+1) := by
  rw [Survey.length,h.row]
  exact Nat.mul_le_mul_right _ (Y.bound _ _)

theorem time_bound (c : Toss ι) (z : Port p N M) :
    Y.length (F.machine.run c) z < (M+1)*(N+1) :=
  (h.limit _ _).trans_lt (Nat.mul_lt_mul_of_pos_right h.short (by omega))

theorem locked (hr : Y.limit*B+R ≤ H) (x : Point) (i : Fin (M+1)) (c : Toss ι) :
    ((ball R x).filter fun y => F.loc (F.mark i y) = y ∧
      Y.locked (F.machine.run c) (F.mark i y)).card ≤ 27*K := by
  let V := Y.starts.filter fun z => Near 1 (parent H x) (F.box z)
  let g := F.machine.run c
  let f := fun z => (ball R x).filter fun y => F.loc (F.mark i y) = y ∧
    asks g z (Y.length g z) (F.mark i y)
  have hc (z) : (f z).card ≤ 1 := by
    apply card_le_one.mpr
    intro y hy u hu
    obtain ⟨_,he,n,_,hn,h₁⟩ := mem_filter.mp hy
    obtain ⟨_,he',m,_,hm,h₂⟩ := mem_filter.mp hu
    have ha : n = m := F.clock.unique_time (z := z) (c := c) rfl
      (hn.trans_lt (h.time_bound c z)) (hm.trans_lt (h.time_bound c z)) (by rw [h₁,h₂]; rfl)
    subst m
    exact he.symm.trans ((congrArg F.loc (h₁.symm.trans h₂)).trans he')
  refine le_trans (card_le_card (t := V.biUnion f) ?_) (card_biUnion_le.trans ?_)
  · intro y hy
    obtain ⟨hm,he,z,hz,ha⟩ := mem_filter.mp hy
    refine mem_biUnion.mpr ⟨z,mem_filter.mpr ⟨hz,?_⟩,mem_filter.mpr ⟨hm,he,ha⟩⟩
    obtain ⟨n,hn',hn,he'⟩ := ha
    have ht : 0 < Y.limit := by
      by_contra! hu
      have he := hn.trans (h.limit c z)
      rw [Nat.eq_zero_of_le_zero hu,zero_mul] at he
      omega
    obtain ⟨h₁,h₂,h₃⟩ := h.observed ht z hz
    have hl := h₂.reverse h₁ h₃ h.range (hn.trans (h.limit c z)) c
    rw [he',he] at hl
    exact close_box (by have := h.range; omega) ((mem_ball.mp hm).trans hl.symm) (by omega)
  refine (sum_le_sum (s := V) (fun z _ => hc z)).trans ?_
  rw [sum_const,smul_eq_mul,mul_one]
  exact count_blocks _ h.load _

end OpenInspect
theorem OpenInspect.deleted (h : F.OpenInspect B K Y) (hr : Y.limit*B+8*B ≤ H)
    (hs : ∀ X, A X → F.OpenSound B X) (hq : ∀ X, A X → F.quiet P c i B K X)
    (hx : Safe H (8*B) A x) :
    (F.lost Y P c i B x).card ≤ 54*K := by
  have hh : 0 < H := by have := h.range; omega
  have hv := h.locked hr x i c
  have hd := quiet_bound (by omega) hh hq hx
  rw [show 54*K = 27*K + 27*K by omega]
  refine le_trans (card_le_card ?_) (card_union_le _ _ |>.trans (Nat.add_le_add hd hv))
  intro y hy
  obtain ⟨hy,hk⟩ := mem_filter.mp hy
  by_cases hl : Live (F.machine.run c) P (F.mark i y)
  · refine mem_union_right _ (mem_filter.mpr ⟨hy,?_,by_contra fun hn => hk ⟨hl,hn⟩⟩)
    exact (hs _ (hx y (mem_ball.mp hy))).read_at ((mem_tiles hh).mpr rfl)
  exact mem_union_left _ (mem_filter.mpr ⟨hy,hl⟩)

structure OpenRow (F : Atlas ι p N M H) (B K a : ℕ)
    (P : Finset (Port p N M)) (c : Toss ι) (i : Fin (M+1)) (X : Point) : Prop where
  sound : F.OpenSound B X
  sparse : F.quiet P c i B K X
  test : Working (F.time X) (F.pick X) (scanRow i) (tolerance K) a c

namespace OpenInspect
variable (h : F.OpenInspect B K Y) (hr : Room H B K Y) (ha : ∀ X, A X → F.OpenRow B K a P c i X)

include h hr ha

theorem deleted' (hx : Safe H (8*B) A x) :
    (F.lost Y P c i B x).card ≤ 54*K :=
  h.deleted hr.local_range (fun X hX => (ha X hX).sound)
    (fun X hX => (ha X hX).sparse) hx

variable [Fintype ι] (I : Current Y F.machine P c) (hp : OnCuts P)
include hp

theorem pair (hx : Safe H (12*B) A x) (hy : Near (B/3) x y)
    (hk : F.stays Y P c i x) (hk' : F.stays Y P c i y)
    (d : ℝ) (hd : 0 ≤ d)
    (he : ∀ z, Near (8*B) x z → F.stays Y P c i z → F.bill I i z ≤ d) :
    (F.value I i x - F.value I i y)^2 ≤ travelCost B a * d := by
  have hg := hr.gap
  have hs := hr.speed
  let X := parent H x
  have ht := ha X hx.center
  let _ : NeZero (3*H) := ⟨by omega⟩
  obtain ⟨u,hu,hux⟩ := venue_at ((mem_tiles (by omega : 0 < H)).mpr
    (rfl : parent H x = X)) ht.sound.pad
  obtain ⟨v,hvy,hv⟩ := venue_near hu (X := X) (y := y) (R := B/3) (by rwa [hux]) (by omega)
  have hm (w) (hw : separation u w ≤ 8*B) : Near (8*B) x (venue H X w) :=
    hux ▸ Interior_near (X := X) hu hw (by omega)
  let V := univ.filter fun w => venue H X w ∈ F.lost Y P c i B x
  have hv' : V.card+2 ≤ tolerance K := by
    have hq : V.card ≤ (F.lost Y P c i B x).card :=
      card_le_card_of_injOn (venue H X) (fun _ h' => (mem_filter.mp h').2) (venue_inj H X).injOn
    exact Nat.add_le_add_right (hq.trans (h.deleted' hr ha
      (fun _ h' => hx _ (h'.mono (by omega))))) 2
  have hℓ (w) (hw : separation u w ≤ 8*B) :
      w ∈ V ↔ ¬ Kept Y (F.machine.run c) P (cut N i,F.seats X w) := by
    simp only [V,lost,mem_filter,mem_univ,true_and,mem_ball,hm w hw]
    rfl
  have hd' (w) (hw : separation u w ≤ 8*B)
      (hl : Kept Y (F.machine.run c) P (cut N i,F.seats X w)) :
      I.debit (cut N i,F.seats X w) ≤ d := by
    have hi := he _ (hm w hw) hl
    have hh : F.home (F.name (venue H X w)) = venue H X w :=
      ht.sound.read _ (hu.shift (by omega))
    rw [bill,ite_eq_left hh] at hi
    exact hi
  have h₁ : F.stays Y P c i (venue H X u) := hux.symm ▸ hk
  have h₂ : F.stays Y P c i (venue H X v) := hvy.symm ▸ hk'
  have hc := ht.sound.view.local_bound F.clock I hp h.row h.cuts
    (ht.sound.speed i) ht.test (hu.mono (by omega)) (q := v) (by omega)
    h₁ h₂ hv' hℓ hd hd'
  change (F.value I i (venue H X u) - F.value I i (venue H X v))^2 ≤ _ at hc
  rwa [hux,hvy] at hc

theorem terrain : Terrain H B A (F.stays Y P c i) (F.value I i) (F.bill I i) (travelCost B a) :=
  ⟨hr.speed,hr.gap,travelCost_nonneg _ _,bill_pos _ _,fun _ hx =>
    survivor (h.deleted' hr ha (fun _ h' => hx _ (h'.mono (by omega)))) hr.tolerance,
    fun _ _ hx hy => h.pair hr ha I hp hx hy⟩

end OpenInspect
variable {ℓ : Layout H} {G : ℕ → Point → Prop} {U : Finset Point}


structure OpenGround (F : Atlas ι p N M H) (ℓ : Layout H) (Y : Survey (Port p N M))
    (P : Finset (Port p N M)) (c : Toss ι) (G : ℕ → Point → Prop) : Prop where
  inspect : F.OpenInspect ℓ.B ℓ.K Y
  range : Y.limit*ℓ.B+8*ℓ.B ≤ H
  cuts : OnCuts P
  layers : Layered ℓ.b ℓ.d G
  fit : ∀ i, i ≠ 0 → ∀ X, G 0 X → F.OpenRow ℓ.B ℓ.K ℓ.a P c i X
  absorb : ∃ Z : Finset Point, ℓ.light 1 Z id ∧ (∀ X ∈ Z, ℓ.trace G X) ∧
    ℓ.capacity ≤ 2*Z.card ∧ F.pins Z ⊆ P ∧ Disjoint Y.starts (F.pins Z)

namespace OpenGround
variable (h : F.OpenGround ℓ Y P c G)
include h

theorem place : Room H ℓ.B ℓ.K Y := ⟨ℓ.speed,ℓ.room,ℓ.gap,h.range⟩

variable [Fintype ι] (I : Current Y F.machine P c)
  {V : Finset E} {f : E → Point} {D : ℝ}

theorem row (hi : i ≠ 0) (hd : 0 ≤ D) (hs : ℓ.light D V (parent H ∘ f))
    (hn : (V.card:ℝ) ≤ D*ℓ.capacity)
    (hf : ∀ v ∈ V, F.sampleAt ℓ Y P c G i (f v)) :
    ∑ v ∈ V, F.value I i (f v)^2 ≤ ℓ.cost * D * rowDebit I i := by
  obtain ⟨Z,hz,ha,hm,hp,he⟩ := h.absorb
  have hw (x : Point) (hx : parent H x ∈ Z) (_ : F.stays Y P c i x) :
      F.value I i x = 0 := by
    have hh : F.mark i x ∈ F.pins Z := mem_pins hx ℓ.width
    rw [value,I.pin (hp hh),flag_zero (disjoint_right.mp he hh)]
  exact (h.inspect.terrain h.place (h.fit i hi) I h.cuts).sample ℓ.side ℓ.scale ℓ.growth h.layers
    hd hs hf hz ha hw (by exact_mod_cast hm) hn (bill_sum I i)

end OpenGround
variable [Fintype ι] (I : Current Y F.machine P c)


def openRows (ℓ : Layout H) (I : Current Y F.machine P c)
    (G : ℕ → Point → Prop) (X : Point) (w : ℝ) :=
  univ.filter fun i => i ≠ 0 ∧ ∃ x, parent H x = X ∧ F.sampleAt ℓ Y P c G i x ∧ w ≤ F.value I i x

namespace OpenGround
variable (h : F.OpenGround ℓ Y P c G) {V : Finset E} {f : E → Point} {D : ℝ} {w : E → ℝ}

include h

theorem each (hd : 0 ≤ D) (hs : ℓ.light D V f) (hn : (V.card:ℝ) ≤ D*ℓ.capacity)
    (hw : ∀ v ∈ V, 0 ≤ w v)
    (hf : ∀ v ∈ V, i ∈ openRows ℓ I G (f v) (w v)) :
    ∑ v ∈ V, (w v)^2 ≤ ℓ.cost * D * rowDebit I i := by
  by_cases hv : V.Nonempty
  · obtain ⟨v,hv⟩ := hv
    have hi := (mem_filter.mp (hf v hv)).2.1
    choose! q hq using fun v hv => (mem_filter.mp (hf v hv)).2.2
    have ht : ℓ.light D V (parent H ∘ q) := Sparse.congr hs fun v hv => (hq v hv).1
    exact (sum_le_sum (fun v hv => pow_le_pow_left₀ (hw v hv) (hq v hv).2.2 2)).trans
      (h.row I hi hd ht hn fun v hv => (hq v hv).2.1)
  rw [not_nonempty_iff_eq_empty.mp hv,sum_empty]
  exact mul_nonneg (mul_nonneg ℓ.nonneg hd) (by unfold rowDebit; exact sum_nonneg fun _ _ => I.debit_nonneg _)

theorem high (hd : 0 ≤ D) (hs : ℓ.light D V f) (hn : (V.card:ℝ) ≤ D*ℓ.capacity)
    (hw : ∀ v ∈ V, 0 ≤ w v)
    (hf : ∀ v ∈ V, S ≤ (openRows ℓ I G (f v) (w v)).card) :
    S * (∑ v ∈ V, w v ^ 2) ≤ ℓ.cost * D * (2*Y.starts.card) := by
  let U := fun i => V.filter (fun v => i ∈ openRows ℓ I G (f v) (w v))
  have hr (i) : ∑ v ∈ U i, w v ^ 2 ≤ ℓ.cost * D * rowDebit I i :=
    h.each I hd (Sparse.mono hs (filter_subset _ _))
      ((Nat.cast_le.mpr (card_filter_le _ _)).trans hn)
      (fun _ hv => hw _ (mem_filter.mp hv).1) (fun _ hv => (mem_filter.mp hv).2)
  refine le_trans ?_ ((sum_le_sum (s := univ) (fun i _ => hr i)).trans ?_)
  · unfold U; simp only [sum_filter]
    rw [sum_comm,mul_sum]
    refine sum_le_sum fun v hv => ?_
    rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hf v hv)) (sq_nonneg _)
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (total_rows I) (mul_nonneg ℓ.nonneg hd)

end OpenGround
end Atlas
end Mott

