module

public import Sweep.OpenExcess

/-! # One-direction return estimate with pins only on the first interior section -/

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


variable {V : Finset Point} {f : Point → Point} {i₀ : Fin (M+1)}
variable [Fintype ι]

def row_failure (F : Atlas ι p N M H) (ℓ : Layout H) (A : Point → Prop)
    (U V : Finset Point) (C S : ℕ) (P : Finset (Port p N M)) (z : Port p N M)
    (c : Toss ι) :=
  let a := F.strip_fitTest ℓ (ℓ.useful A) P c
  lostHalf ℓ U a ∨ lostHalf ℓ V a ∨ ¬F.reached ℓ C S z c ∨ ¬ℓ.useful a (F.box z)

theorem row_failure_rate (h : F.OpenSeason ℓ (ℓ.useful A) C S ε) (hc : Costs ℓ M C S ε)
    (hp : F.InteriorAvoid ℓ (ℓ.useful A) ε P) (hu : Anchors ℓ A M q U V f)
    (ht : F.Trial ℓ (ℓ.useful A) T) (late : Late C S T) (hz : z ∈ T) :
    (fair ι).law.event (row_failure F ℓ A U V C S P z) ≤ ε^6+15*ε^15 := by
  let a := F.strip_fitTest ℓ (ℓ.useful A) P
  let W := (fair ι).law
  have hn : 0 ≤ 3*ε^15 := by have := hc.positive; positivity
  have hl := half_rate (Q := W) (test := a) (U := U) hn
    (fun X hX => h.lost hc hp (hu.first X hX))
  have hl' := half_rate (Q := W) (test := a) (U := V) hn
    (fun X hX => h.lost hc hp (hu.second X hX))
  have hb := h.backward z (ht.listed _ hz) (by have := late z hz; omega) (ht.use _ hz)
  have hf := h.lost hc hp (ht.use _ hz)
  have h₁ := W.event_or (fun c => ¬ F.reached ℓ C S z c) (fun c => ¬ℓ.useful (a c) (F.box z))
  have h₂ := W.event_or (fun c => lostHalf ℓ V (a c))
    (fun c => ¬ F.reached ℓ C S z c ∨ ¬ℓ.useful (a c) (F.box z))
  have h₃ := W.event_or (fun c => lostHalf ℓ U (a c))
    (fun c => lostHalf ℓ V (a c) ∨ ¬ F.reached ℓ C S z c ∨ ¬ℓ.useful (a c) (F.box z))
  exact h₃.trans ((add_le_add hl (h₂.trans (add_le_add hl'
    (h₁.trans (add_le_add hb hf))))).trans_eq (by ring))

theorem open_success (h : F.OpenSeason ℓ (ℓ.useful A) C S ε) (hc : Costs ℓ M C S ε)
    (hu : Anchors ℓ A M q U V f) (ht : F.Trial ℓ (ℓ.useful A) T)
    (late : Late C S T) (hi : i₀.val = 1) (hP : OnCuts P) (he : locatedPosts F ℓ.B U f i₀ ⊆ P) (hd : Disjoint T (locatedPosts F ℓ.B U f i₀))
    (hq : 0 ≤ q) (I : Current (F.search ℓ.B C S T) F.machine P c)
    (hz : z ∈ T) (hn : ¬ row_failure F ℓ A U V C S P z c) :
    OpenFrame F ℓ (F.search ℓ.B C S T) P c (F.strip_forest ℓ A P c) ∧
      (∀ i, i ≠ 0 → levelAt I ℓ (F.strip_forest ℓ A P c) i ≤ 2*q) ∧
      F.reached ℓ C S z c ∧ ℓ.trace (F.strip_forest ℓ A P c) (F.box z) := by
  let u := F.strip_fitTest ℓ (ℓ.useful A) P c
  have hb : OpenFrame F ℓ (F.search ℓ.B C S T) P c (F.strip_forest ℓ A P c) :=
    ⟨ht.strip_inspect h.sound late hc.rows,hc.rows.initial,hP,ℓ.layer _ _,
      fun i hi _ h' => strip_forest_fit h' i hi⟩
  simp only [row_failure,lostHalf,not_or,not_lt,not_not] at hn
  refine ⟨hb,?_,hn.2.2.1,joint_trace (ht.use z hz) hn.2.2.2⟩
  have h₁ : keep ℓ U u ⊆ U := filter_subset _ _
  have h₂ : keep ℓ V u ⊆ V := filter_subset _ _
  exact hb.levels I hi hu.width (Sparse.mono hu.pre h₁)
    (fun X hx => joint_trace (hu.first X (h₁ hx)) (mem_filter.mp hx).2)
    (fun X hx => hu.core X (h₁ hx)) ((located_mono h₁).trans he) (Disjoint.mono_right (located_mono h₁) hd)
    (Sparse.mono hu.post h₂) (fun X hx => joint_trace (hu.second X (h₂ hx)) (mem_filter.mp hx).2)
    hq ht.count hu.size hn.1 hn.2.1

theorem open_mean_return (h : F.OpenSeason ℓ (ℓ.useful A) C S ε) (hc : Costs ℓ M C S ε)
    (hu : Anchors ℓ A M (ε^5) U V f) (ht : F.Trial ℓ (ℓ.useful A) T)
    (late : Late C S T) (hi : i₀.val = 1) (hP : OnCuts P) (he : locatedPosts F ℓ.B U f i₀ ⊆ P) (hd : Disjoint T (locatedPosts F ℓ.B U f i₀))
    (hp : F.InteriorAvoid ℓ (ℓ.useful A) ε P) (hT : T ⊆ P) :
    ∑ z ∈ T, (fair ι).law.event (fun c => nextPin (F.machine.run c) P z ∈ T) ≤
      T.card * ε^4 := by
  let Y := F.search ℓ.B C S T
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (three_quartic hc) (Nat.cast_nonneg _))
  refine F.machine.mean_bound (fair _) (F.machine.expose P (Y.asked F.machine)) hT
    (row_failure F ℓ A U V C S P) (fun _ hz => row_failure_rate h hc hp hu ht late hz) ?_
  intro c
  exact open_excess ht h.sound late hc.rows (Y.current F.clock.toBuilt hT c) _ (G := F.strip_forest ℓ A P c)
    (fun _ hz hn => open_success h hc hu ht late hi hP he hd (pow_nonneg hc.positive.le _)
      _ hz hn) (pow_pos hc.positive _) hc.duration hc.price

end Mott.Wind
