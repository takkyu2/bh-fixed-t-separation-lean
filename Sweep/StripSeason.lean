module

public import Sweep.StripRisk
public import Mott.Sheet

/-! # Single-direction estimates with an interior avoidance hypothesis -/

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

variable {ε q δ : ℝ}

variable {V : Finset Point}

variable {z₀ : Port p N M}

variable {k₀ j : ℕ} {θ : ℝ}


theorem OpenSound.entry [Fintype ι] [NeZero (3*H)]
    (hs : F.OpenSound ℓ.B (F.box z)) (hz : F.Listed z) (hl : C ≤ z.1.1.val)
    (hu : Sheet ℓ N M R b k₀ j C S θ ε) (hr : RangeOK ℓ C S M)
    (ht : Screen R b k₀ j (tolerance ℓ.K) ℓ.a θ (F.time (F.box z))) :
    (fair ι).law.event (fun c => ¬ F.reached ℓ C S z c) ≤ ε^6 := by
  obtain ⟨u,hp,_,he⟩ := hs.center hz rfl ℓ.width
  let D := 2^25*budget k₀ j
  have hd : 4*D < H := hu.width
  let T := F.goal ℓ.B S (F.box z)
  have hw (v) (hv : Inward u (aim u) (S*ℓ.B+32*ℓ.B) D v) :
      T (F.seats (F.box z) v) := by
    obtain ⟨hv',he'⟩ := aim_deep hs.pad hp hd hv
    unfold T goal
    rw [hs.read v (hv'.mono ℓ.width)]
    exact ⟨rfl,he'⟩
  have hv : C * (256*R)+2 ≤ H := by
    rw [← hu.speed]
    have := hr.initial; have := ℓ.speed; omega
  have hh := hs.view.enters T (i := z.1.1) hu.plan hl ht hu.enough
    (hp.mono hv) (aim u) hw hu.starts hu.buffer le_rfl (by omega) hu.divides
  rw [← he] at hh
  exact hh.trans hu.escape


variable [Fintype ι]

structure OpenSeason (F : Atlas ι p N M H) (ℓ : Layout H) (A : Point → Prop)
    (C S : ℕ) (ε : ℝ) : Prop where
  crowded : options M H ℓ.B ℓ.K * ε^(ℓ.K/2) ≤ ε^32768
  sound : ∀ X, A X → F.OpenSound ℓ.B X
  disjoint : ∀ X, A X → ∀ Z, A Z → ¬Near 7 X Z →
    ∀ j, (F.pick X).sees j → ¬(F.pick Z).sees j
  forward : ∀ X, A X → (fair ι).law.event (fun c => ¬ F.works ℓ X c) ≤ ε^32768
  backward : ∀ z, F.Listed z → C ≤ z.1.1.val → A (F.box z) →
    (fair ι).law.event (fun c => ¬ F.reached ℓ C S z c) ≤ ε^6

def strip_fitTest (F : Atlas ι p N M H) (ℓ : Layout H) (A : Point → Prop)
    (P : Finset (Port p N M)) (c : Toss ι) (X : Point) :=
  A X → ∀ i, i ≠ 0 → F.OpenRow ℓ.B ℓ.K ℓ.a P c i X

namespace OpenSeason
variable (h : F.OpenSeason ℓ A C S ε)
include h

theorem forward_joint (he : 0 < ε) (hs : Separated V) :
    (fair ι).law.event (misses (F.rowTest ℓ A) V) ≤ (ε^32768)^V.card := by
  by_cases hx : ∀ X ∈ V, A X
  swap
  · rw [event_none (fun c h' => hx fun X hX =>
      by_contra fun hn => h' X hX fun h₀ => (hn h₀).elim)]
    positivity
  refine le_trans ?_ ((fair ι).independent_upper
    (S := fun X => (F.pick X).sees) (A := fun X c => ¬ F.works ℓ X c) (I := V)
    (fun X _ => works_local _ _ _) (fun X hX Z hZ hn =>
      h.disjoint _ (hx _ hX) _ (hx _ hZ) (hs _ hX _ hZ hn))
    (fun X hX => h.forward _ (hx _ hX)))
  exact Weighted.event_mono _ fun c _ he X hX hf => he X hX fun _ => hf

theorem rare (h₀ : Costs ℓ M C S ε) (hp : F.InteriorAvoid ℓ A ε P) :
    Rare ℓ.b ℓ.n 1 (fair ι).law (F.strip_fitTest ℓ A P) 1 (ε^15) := by
  have hs := h₀.small
  apply rare_of_separated ℓ.base_pos zero_le_one h₀.positive (by linarith) h₀.forks
  intro V hv hf
  rw [one_mul]
  exact two_causes h₀.positive (by linarith)
    (fun _ hu => h.forward_joint h₀.positive (hf.mono hu))
    (fun _ hu => open_dark_joint hp h₀.positive (by linarith) h₀.spatial h.sound h.crowded
      (hv.mono hu) (hf.mono hu))
    (fun _ _ _ _ hw hd hA i hi => ⟨h.sound _ hA,hd hA i hi,hw hA i⟩)

end OpenSeason
def strip_forest (F : Atlas ι p N M H) (ℓ : Layout H) (A : Point → Prop)
    (P : Finset (Port p N M)) (c : Toss ι) :=
  ℓ.jointTree A (F.strip_fitTest ℓ (ℓ.useful A) P c)

omit [Fintype ι] in
theorem strip_forest_fit (h : F.strip_forest ℓ A P c 0 X) (i : Fin (M+1)) (hi : i ≠ 0) :
    F.OpenRow ℓ.B ℓ.K ℓ.a P c i X := by
  obtain ⟨h₁,h₂⟩ := useful_iff.mp h
  exact accepted h₂ h₁ i hi

omit [Fintype ι] in
theorem Seed.strip_ground (h : Seed ℓ A U) (ht : F.Trial ℓ (ℓ.useful A) T)
    (late : Late C S T) (hs : ∀ X, ℓ.useful A X → F.OpenSound ℓ.B X) (hr : RangeOK ℓ C S M)
    (hh : 8 ≤ ℓ.σ^2) (hp : OnCuts P)
    (hu : F.pins U ⊆ P) (hd : Disjoint T (F.pins U))
    (hn : ¬shortage ℓ U (F.strip_fitTest ℓ (ℓ.useful A) P c)) :
    F.OpenGround ℓ (F.search ℓ.B C S T) P c (F.strip_forest ℓ A P c) := by
  let V := keep ℓ U (F.strip_fitTest ℓ (ℓ.useful A) P c)
  have hv : V ⊆ U := filter_subset _ _
  have hv' := pin_mono (F := F) hv
  refine ⟨ht.strip_inspect hs late hr,hr.initial,hp,ℓ.layer _ _,fun i hi _ h' => strip_forest_fit h' i hi,
    V,?_,?_,le_of_not_gt hn,hv'.trans hu,Disjoint.mono_right hv' hd⟩
  · simpa only [Layout.light,Nat.cast_one] using (h.spread.mono hv).sparse
      (d := ℓ.d) hh
  intro X hx
  exact joint_trace (h.good X (hv hx)) (mem_filter.mp hx).2

namespace OpenSeason
variable (h : F.OpenSeason ℓ (ℓ.useful A) C S ε) (hc : Costs ℓ M C S ε)
  (hp : F.InteriorAvoid ℓ (ℓ.useful A) ε P)

include h hc hp

theorem lost (hx : ℓ.useful A X) :
    (fair ι).law.event (fun c => ¬ℓ.useful (F.strip_fitTest ℓ (ℓ.useful A) P c) X) ≤ 3*ε^15 := by
  refine ((h.rare hc hp).leaf hc.small15 ℓ.height hx.1).trans ?_
  linarith only [hc.tall]

theorem pass_bound (hu : Seed ℓ A U) (ht : F.Trial ℓ (ℓ.useful A) T)
    (late : Late C S T) (hP : OnCuts P) (he : F.pins U ⊆ P) (hd : Disjoint T (F.pins U)) (hz : z ∈ T) :
    (fair ι).law.event (fun c => ¬ F.strip_passes ℓ C S P T (F.strip_forest ℓ A P) z c) ≤
      ε^6+9*ε^15 := by
  let f := F.strip_fitTest ℓ (ℓ.useful A) P
  let W := (fair ι).law
  have hl := half_lost (Q := W) (test := f) hu.size
    (fun X hX => h.lost hc hp (hu.good X hX))
  have hb := h.backward z (ht.listed _ hz) (by have := late z hz; omega) (ht.use _ hz)
  have hf := h.lost hc hp (ht.use _ hz)
  have h₁ := W.event_or (fun c => ¬ F.reached ℓ C S z c)
    (fun c => ¬ℓ.useful (f c) (F.box z))
  have h₂ := W.event_or (fun c => shortage ℓ U (f c))
    (fun c => ¬ F.reached ℓ C S z c ∨ ¬ℓ.useful (f c) (F.box z))
  refine le_trans (W.event_mono ?_) (h₂.trans ((add_le_add hl
    (h₁.trans (add_le_add hb hf))).trans_eq (by ring)))
  intro c _ hn
  by_contra! ht'
  exact hn ⟨hu.strip_ground ht late h.sound hc.rows hc.spatial hP he hd ht'.1,
    ht'.2.1,joint_trace (ht.use _ hz) ht'.2.2⟩


theorem late_return (hu : Seed ℓ A U) (ht : F.Trial ℓ (ℓ.useful A) T)
    (late : Late C S T) (hP : OnCuts P) (he : F.pins U ⊆ P)
    (hd : Disjoint T (F.pins U)) (htp : T ⊆ P) :
    ∑ z ∈ T, (fair ι).law.event (fun c => nextPin (F.machine.run c) P z ∈ T) ≤
      T.card * ε^4 := by
  have hh := ht.strip_returns h.sound late hc.rows htp (pow_pos hc.positive 5)
    hc.duration hc.price (fun z hz => h.pass_bound hc hp hu ht late hP he hd hz)
  exact hh.trans (mul_le_mul_of_nonneg_left hc.quartic (Nat.cast_nonneg _))

end OpenSeason
end Atlas
end Mott

