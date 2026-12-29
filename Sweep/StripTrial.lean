module

public import Sweep.StripRows

/-! # Late trials and the corresponding return-current bound -/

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

variable {ℓ : Layout H} {G : ℕ → Point → Prop} {U : Finset Point}

variable {C : ℕ}



def Late (C S : ℕ) (T : Finset (Port p N M)) := ∀ z ∈ T, C+S < z.1.1.val

theorem earlier_cut {a : ℕ} (h : a < i.val) : (i-(a:Fin (M+1))).val = i.val - a := by
  rw [Fin.natCast_eq_mk (h.trans i.isLt)]
  exact Fin.sub_val_of_le h.le

theorem late_stop (h : C+S < z.1.1.val) (hz : z ∈ T) (ht : OnCuts T)
    (F : Atlas ι p N M H) (c : Toss ι) :
    S < (back (F.machine.run c) z ((F.search ℓ.B C S T).length (F.machine.run c) z)).1.1.val := by
  let Y := F.search ℓ.B C S T
  have hb : Y.stops (F.machine.run c) z ≤ C := Y.bound _ _
  rw [F.clock.back_time,Survey.length,show z.1 = (z.1.1,0) from Prod.ext rfl (ht z hz)]
  change S < (rewind (z.1.1,(0:Fin (N+1))) (Y.stops (F.machine.run c) z * (N+1))).1.val
  rw [rewind_cut,earlier_cut (show Y.stops (F.machine.run c) z < z.1.1.val by omega)]
  omega

namespace Trial
variable (h : F.Trial ℓ A T) (ha : ∀ X, A X → F.OpenSound ℓ.B X) (late : Late C S T)
  (hr : RangeOK ℓ C S M)

include h ha late hr

theorem strip_inspect : F.OpenInspect ℓ.B ℓ.K (F.search ℓ.B C S T) := by
  have ht := hr.short; have hu := hr.initial; have hb := ℓ.speed
  refine ⟨rfl,by change C < M+1; omega,by change C*ℓ.B+3 ≤ H; omega,
    h.oncuts,fun _ z hz => ⟨h.listed z hz,ha _ (h.use z hz),by change C ≤ _; have := late z hz; omega⟩,?_⟩
  intro X
  change (T.filter fun z => F.box z = X).card ≤ ℓ.K
  exact_mod_cast Sparse.bottom h.light X

variable [Fintype ι] (I : Current (F.search ℓ.B C S T) F.machine P c)

theorem strip_fresh (hz : z ∈ T) : I.Fresh z ((C+S)*(N+1)) := by
  have hs := ha _ (h.use z hz)
  obtain ⟨u,hu,he,he'⟩ := hs.center (h.listed z hz) rfl ℓ.width
  refine hs.view.fresh (late z hz).le hs.speed (hu.mono hr.full) hr.short he' ?_ I
  intro v hv t ht
  let w := (t,F.seats (F.box z) v)
  have hv' : F.loc w = venue H (F.box z) v :=
    hs.read v (hu.shift (by have := hr.full; omega))
  have hn : Near ((C+S)*ℓ.B) (F.loc z) (F.loc w) := by
    rw [hv',← he]
    exact Interior_near hu hv (by have := hr.full; omega)
  have hq := h.same z hz w ht (close_box ℓ.width hn (by have := hr.full; omega))
  exact Prod.ext hq (h.listed w ht).cut

theorem strip_all_fresh (z : Port p N M) (hz : z ∈ T) :
    I.Fresh z ((F.search ℓ.B C S T).length (F.machine.run c) z) := by
  have hl := (h.strip_inspect ha late hr).limit c z
  exact fun j hj hd => h.strip_fresh ha late hr I hz j hj
    (hd.trans (hl.trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))))

end Trial
namespace Trial
variable (h : F.Trial ℓ A T) (ha : ∀ X, A X → F.OpenSound ℓ.B X) (late : Late C S T)
  (hr : RangeOK ℓ C S M)
  [Fintype ι] (I : Current (F.search ℓ.B C S T) F.machine P c)

include h ha late hr


theorem strip_many (hz : z ∈ T) (hi : 0 < I.inflow z)
    (hf : F.reached ℓ C S z c) (hg : ℓ.trace G (F.box z)) :
    S ≤ (openRows ℓ I G (F.box z) (I.inflow z)).card := by
  let Y := F.search ℓ.B C S T
  let v := back (F.machine.run c) z (Y.length (F.machine.run c) z)
  obtain ⟨hv,hd⟩ := hf.stop hz h.oncuts
  have hs := ha _ (h.use z hz)
  obtain ⟨u,hu,he,he'⟩ := hs.center hv hd.owner ℓ.width
  have hl : S < v.1.1.val := late_stop (ℓ := ℓ) (C := C) (S := S) (late z hz) hz h.oncuts F c
  let f := fun j : ℕ => v.1.1 - (↑(j+1) : Fin (M+1))
  have hinj := distinct_rows (by have := hr.short; omega : S < M+1) v.1.1
  refine le_trans (b := ((range S).image f).card) ?_ (card_le_card ?_)
  · rw [card_image_of_injOn hinj,card_range]
  intro i hi'
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hi'
  obtain ⟨w,hw,hk,hw'⟩ := I.open_peak hz hi rfl (h.strip_fresh ha late hr I hz)
    (h.strip_all_fresh ha late hr I) hl.le hs.view hs.speed (hu.mono hr.last) he'
    (Nat.succ_pos j) (mem_range.mp hj) le_rfl
  have hn := Interior_near (X := F.box z) hu hw (by have := hr.last; omega)
  rw [he] at hn
  have hq := hd.shift hn (d := 32*ℓ.B) le_rfl
  refine mem_filter.mpr ⟨mem_univ _,?_,venue H (F.box z) w,hq.owner,⟨?_,?_,hk⟩,hw'⟩
  · intro heq
    have eqv := congrArg Fin.val heq
    change (v.1.1 - (↑(j+1) : Fin (M+1))).val = 0 at eqv
    rw [earlier_cut (show j+1 < v.1.1.val from lt_of_le_of_lt (mem_range.mp hj) hl)] at eqv
    have := mem_range.mp hj; omega
  · rwa [hq.owner]
  exact hq.safe (Inside.bottom hg)

end Trial
namespace Trial
variable (h : F.Trial ℓ A T) (ha : ∀ X, A X → F.OpenSound ℓ.B X) (late : Late C S T)
  (hr : RangeOK ℓ C S M)
  [Fintype ι] (I : Current (F.search ℓ.B C S T) F.machine P c)

include h ha late hr


theorem strip_bill (hg : F.OpenGround ℓ (F.search ℓ.B C S T) P c G)
    {V : Finset (Port p N M)} (hv : V ⊆ T)
    (he : ∀ v ∈ V, 0 < I.inflow v ∧ F.reached ℓ C S v c ∧ ℓ.trace G (F.box v)) :
    S * (∑ z ∈ V, I.inflow z ^ 2) ≤ ℓ.cost * ℓ.K * (2*T.card) := by
  have hn := (card_le_card hv).trans h.count
  exact hg.high I (Nat.cast_nonneg _) (Sparse.mono h.light hv) (by exact_mod_cast hn)
    (fun _ _ => (I.in_unit _).1) (fun z hz =>
      h.strip_many ha late hr I (hv hz) (he z hz).1 (he z hz).2.1 (he z hz).2.2)

theorem strip_paid (bad : Port p N M → Prop)
    (hg : ∀ z ∈ T, ¬bad z → F.OpenGround ℓ (F.search ℓ.B C S T) P c G ∧
      F.reached ℓ C S z c ∧ ℓ.trace G (F.box z))
    {q : ℝ} (hq : 0 < q) (hs : 0 < S) (hd : 2*(ℓ.cost*ℓ.K) ≤ S*q^2) :
    ∑ z ∈ T, I.inflow z ≤ q*T.card + ∑ z ∈ T, flag (bad z) := by
  apply pay_exceptions bad I.in_unit
  let V := T.filter (fun z => ¬bad z ∧ 0 < I.inflow z)
  change (∑ z ∈ V, I.inflow z) ≤ _
  rcases eq_empty_or_nonempty V with he|he
  · rw [he,sum_empty]; positivity
  obtain ⟨z,hz⟩ := he
  have he' (v) (hv : v ∈ V) := hg v (mem_filter.mp hv).1 (mem_filter.mp hv).2.1
  exact pay_average (filter_subset _ _) hq hs hd (h.strip_bill ha late hr I (he' z hz).1
    (filter_subset _ _) (fun v hv => ⟨(mem_filter.mp hv).2.2,(he' v hv).2⟩))

end Trial
variable [Fintype ι] {ε q δ : ℝ}


def strip_passes (F : Atlas ι p N M H) (ℓ : Layout H) (C S : ℕ)
    (P T : Finset (Port p N M)) (G : Toss ι → ℕ → Point → Prop)
    (z : Port p N M) (c : Toss ι) :=
  F.OpenGround ℓ (F.search ℓ.B C S T) P c (G c) ∧ F.reached ℓ C S z c ∧
    ℓ.trace (G c) (F.box z)

theorem Trial.strip_returns (h : F.Trial ℓ A T) (ha : ∀ X, A X → F.OpenSound ℓ.B X) (late : Late C S T)
    (hr : RangeOK ℓ C S M) (ht : T ⊆ P) (hq : 0 < q) (hs : 0 < S)
    (hd : 2*(ℓ.cost*ℓ.K) ≤ S*q^2)
    {G : Toss ι → ℕ → Point → Prop}
    (hg : ∀ z ∈ T, (fair ι).law.event (fun c => ¬F.strip_passes ℓ C S P T G z c) ≤ δ) :
    ∑ z ∈ T, (fair ι).law.event (fun c => nextPin (F.machine.run c) P z ∈ T) ≤
      T.card * (q+δ) := by
  let Y := F.search ℓ.B C S T
  apply F.machine.mean_bound (fair _) (F.machine.expose P (Y.asked F.machine)) ht
    (fun z c => ¬F.strip_passes ℓ C S P T G z c) hg
  intro c
  exact h.strip_paid ha late hr (Y.current F.clock.toBuilt ht c) _
    (G := G c) (fun _ _ h' => by_contra h') hq hs hd

end Atlas
end Mott

