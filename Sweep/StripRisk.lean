module

public import Sweep.StripTrial

/-! # Interior crowding and the half-exponent estimate -/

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


variable {g : Entries M H B K V}

theorem open_selection (u : ↥V) (h : F.OpenSound B u.val) (hz : z ∈ F.select g u) :
    F.Listed z ∧ F.box z = u.val ∧ z.1.1 = (g u).val.1 := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  have hv := clump_spec (mem_product.mp (g u).property).2
  obtain ⟨_,h₁,h₂⟩ := h.label (hv.1 hx) (g u).val.1
  exact ⟨h₁,h₂,rfl⟩

theorem open_select_card (g : Entries M H B K V) (u : ↥V) (h : F.OpenSound B u.val) :
    (F.select g u).card = K := by
  have hv := clump_spec (mem_product.mp (g u).property).2
  refine (card_image_of_injOn ?_).trans hv.2
  intro x hx y hy he
  exact (h.read_at (hv.1 hx)).symm.trans
    ((congrArg F.loc he).trans (h.read_at (hv.1 hy)))

theorem open_subjects_card (g : Entries M H B K V) (h : ∀ X ∈ V, F.OpenSound B X) :
    (F.subjects g).card = V.card*K := by
  have hd : (↑(univ : Finset (↥V)) : Set (↥V)).PairwiseDisjoint (F.select g) := by
    intro u _ v _ hn
    exact disjoint_left.mpr fun _ hu hv => hn (Subtype.ext
      ((open_selection u (h _ u.property) hu).2.1.symm.trans (open_selection v (h _ v.property) hv).2.1))
  rw [subjects,card_biUnion hd]
  simp only [fun u => open_select_card g u (h _ u.property),sum_const,smul_eq_mul,
    card_univ,Fintype.card_coe]

theorem open_subjects_trial (g : Entries M H ℓ.B ℓ.K V) (h : Spread ℓ.b ℓ.n 1 V)
    (hh : 8 ≤ ℓ.σ^2) (hf : Separated V) (ha : ∀ X ∈ V, A X)
    (hs : ∀ X ∈ V, F.OpenSound ℓ.B X) : F.Trial ℓ A (F.subjects g) := by
  have he (z) (hz : z ∈ F.subjects g) :
      ∃ u : ↥V, z ∈ F.select g u ∧ F.Listed z ∧ F.box z = u.val ∧ z.1.1 = (g u).val.1 := by
    obtain ⟨u,_,hu⟩ := mem_biUnion.mp hz
    exact ⟨u,hu,open_selection u (hs _ u.property) hu⟩
  apply regroup h hh _ _ _ ha
  · intro z hz v hv hn
    obtain ⟨u,_,_,h₁,h₂⟩ := he z hz
    obtain ⟨u',_,_,h₃,h₄⟩ := he v hv
    rw [h₁,h₃] at hn
    have hh' : u = u' := Subtype.ext (by_contra fun h' =>
      hf _ u.property _ u'.property h' (hn.mono (by decide)))
    rw [h₂,h₄,hh']
  · intro z hz
    obtain ⟨u,_,_,h',_⟩ := he z hz
    exact h'.symm ▸ u.property
  · intro X hX
    apply le_trans (card_le_card _) (open_select_card g ⟨X,hX⟩ (hs _ hX)).le
    intro z hz
    obtain ⟨u,hu,_,he',_⟩ := he z (mem_filter.mp hz).1
    have hh' : (⟨X,hX⟩ : ↥V) = u := Subtype.ext ((mem_filter.mp hz).2.symm.trans he')
    rwa [hh']
  intro z hz
  obtain ⟨_,_,hl,_⟩ := he z hz
  exact hl


def InStrip (T : Finset (Port p N M)) := ∀ z ∈ T, z.1.1 ≠ 0

variable [Fintype ι]

def InteriorAvoid (F : Atlas ι p N M H) (ℓ : Layout H) (A : Point → Prop) (ε : ℝ)
    (P : Finset (Port p N M)) :=
  ∀ T, F.Trial ℓ A T → InStrip T → Disjoint T P →
    (fair ι).law.event (fun c => ∀ z ∈ T, ¬ Live (F.machine.run c) P z) ≤ ε^((T.card+1)/2)

theorem InteriorAvoid.event (h : F.InteriorAvoid ℓ A ε P) (he : 0 ≤ ε) (ht : F.Trial ℓ A T) (hi : InStrip T) :
    (fair ι).law.event (fun c => ∀ z ∈ T, ¬ Live (F.machine.run c) P z) ≤ ε^((T.card+1)/2) := by
  by_cases hd : Disjoint T P
  · exact h _ ht hi hd
  obtain ⟨z,hz,hp⟩ := not_disjoint_iff.mp hd
  rw [event_none (fun c hh => hh z hz ⟨z,hp,.rfl⟩)]
  positivity

def open_darkTest (F : Atlas ι p N M H) (ℓ : Layout H) (A : Point → Prop)
    (P : Finset (Port p N M)) (c : Toss ι) (X : Point) :=
  A X → ∀ i, i ≠ 0 → F.quiet P c i ℓ.B ℓ.K X

omit [Fintype ι] in
theorem open_entries_witness (h : misses (F.open_darkTest ℓ A P) V c) :
    ∃ g : Entries M H ℓ.B ℓ.K V, InStrip (F.subjects g) ∧ ∀ z ∈ F.subjects g, ¬ Live (F.machine.run c) P z := by
  have hh (X : ↥V) : ∃ w : ↥(menu M H ℓ.B ℓ.K X.val), w.val.1 ≠ 0 ∧ ∀ y ∈ w.val.2, F.dark P c w.val.1 y := by
    have hn := h _ X.property
    unfold open_darkTest at hn
    obtain ⟨i,hi⟩ := not_forall.mp (not_imp.mp hn).2
    obtain ⟨hnz,hi⟩ := not_imp.mp hi
    obtain ⟨U,hu,ha⟩ := not_quiet ℓ.width hi
    exact ⟨⟨(i,U),mem_product.mpr ⟨mem_univ _,hu⟩⟩,hnz,ha⟩
  choose g hg using hh
  refine ⟨g,?_,?_⟩
  · intro z hz
    obtain ⟨u,_,hu⟩ := mem_biUnion.mp hz
    obtain ⟨x,_,rfl⟩ := mem_image.mp hu
    exact (hg u).1
  intro z hz
  obtain ⟨u,_,hu⟩ := mem_biUnion.mp hz
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
  exact (hg u).2 x hx

theorem open_dark_joint (h : F.InteriorAvoid ℓ A ε P) (he : 0 < ε) (hle : ε ≤ 1) (hh : 8 ≤ ℓ.σ^2)
    (ha : ∀ X, A X → F.OpenSound ℓ.B X)
    (ho : options M H ℓ.B ℓ.K * ε^(ℓ.K/2) ≤ ε^32768)
    (hv : Spread ℓ.b ℓ.n 1 V) (hs : Separated V) :
    (fair ι).law.event (misses (F.open_darkTest ℓ A P) V) ≤ (ε^32768)^V.card := by
  by_cases hx : ∀ X ∈ V, A X
  swap
  · rw [event_none (fun c h' => hx fun X hX =>
      by_contra fun hn => h' X hX fun h₀ => (hn h₀).elim)]
    positivity
  have ht (X) (hX : X ∈ V) := ha _ (hx X hX)
  let event := fun (g : Entries M H ℓ.B ℓ.K V) (c : Toss ι) =>
    InStrip (F.subjects g) ∧ ∀ z ∈ F.subjects g, ¬ Live (F.machine.run c) P z
  have hp (g) : (fair ι).law.event (event g) ≤ ε^(ℓ.K/2*V.card) := by
    by_cases hi : InStrip (F.subjects g)
    swap
    · rw [event_none (fun _ hh => hi hh.1)]; positivity
    refine ((fair ι).law.event_mono (fun _ _ h => h.2)).trans
      ((h.event he.le (open_subjects_trial g hv hh hs hx ht) hi).trans ?_)
    apply pow_le_pow_of_le_one he.le hle
    rw [open_subjects_card g ht,Nat.le_div_iff_mul_le (by decide : 0 < 2),mul_right_comm]
    exact (Nat.mul_le_mul_right V.card (Nat.div_mul_le_self _ _)).trans
      (by rw [Nat.mul_comm]; omega)
  refine ((fair ι).law.event_union univ event (fun c _ hc => by
    obtain ⟨g,hg⟩ := open_entries_witness hc; exact ⟨g,mem_univ _,hg⟩)).trans
      ((sum_le_sum (fun g _ => hp g)).trans ?_)
  rw [sum_const,card_univ,nsmul_eq_mul,pow_mul]
  have hc := entries_size M H ℓ.B ℓ.K V
  refine le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (by positivity)) ?_
  rw [Nat.cast_pow,← mul_pow]
  exact pow_le_pow_left₀ (by positivity) ho _

end Atlas
end Mott

