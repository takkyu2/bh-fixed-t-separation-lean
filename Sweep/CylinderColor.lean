module

public import Sweep.CellFailure

/-! # Joint failure estimates from separated families, including the seam -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott.Cylinder
set_option synthInstance.maxSize 512

open BoxGrid
variable {Ω κ : Type} {b c d k n r R H a m : ℕ}
  {x y z X Y Z : Node} {U V W : Finset Node}
  {P : Weighted Ω} {D θ ε : ℝ} {test : Ω → Node → Prop}


def spanTime (m : ℕ) (U : Finset Node) := ∀ x ∈ U, x.1 < m

def Gap (m i j : ℕ) :=
  i+1 < j ∧ j+1 < i+m ∨ j+1 < i ∧ i+1 < j+m

structure Apart (m : ℕ) (V : Finset Node) : Prop where
  range : spanTime m V
  spatial : ∀ i, Separated (column V i)
  clock : ∀ x ∈ V, ∀ y ∈ V, x.1 ≠ y.1 → Gap m x.1 y.1

theorem Apart.mono (h : Apart m U) (hv : V ⊆ U) : Apart m V :=
  ⟨fun x hx => h.range x (hv hx),fun i =>
    (h.spatial i).mono (fun _ hx => mem_column.mpr (hv (mem_column.mp hx))),
    fun x hx y hy => h.clock x (hv hx) y (hv hy)⟩

def shade (x : Node) : Fin 3 × Site 8 :=
  (if x.1 = 0 then 2 else ⟨x.1 % 2,by omega⟩,color x.2)

theorem select_apart (h : spanTime m U) :
    ∃ V ⊆ U, Apart m V ∧ U.card ≤ 1536*V.card := by
  let f := fun u => (U.filter (fun x => shade x = u)).card
  obtain ⟨u,_,hu⟩ := exists_max_image univ f univ_nonempty
  refine ⟨U.filter (fun x => shade x = u),filter_subset _ _,
    ⟨fun x hx => h x (mem_filter.mp hx).1,?_,?_⟩,?_⟩
  · intro i x hx y hy hn hh
    have h₁ := (mem_filter.mp (mem_column.mp hx)).2
    have h₂ := (mem_filter.mp (mem_column.mp hy)).2
    exact hn (color_eq hh (congrArg Prod.snd (h₁.trans h₂.symm)))
  · intro x hx y hy hn
    obtain ⟨hx,h₁⟩ := mem_filter.mp hx
    obtain ⟨hy,h₂⟩ := mem_filter.mp hy
    have he := congrArg (fun u => u.1.val) (h₁.trans h₂.symm)
    have := h x hx
    have := h y hy
    unfold Gap
    simp only [shade] at he
    split at he <;> split at he <;> simp at he <;> omega
  have ht := count_by (f := shade) (S := U) (T := univ)
    (fun _ _ => mem_univ _) (fun u hu' => hu u hu')
  rw [card_univ,Fintype.card_prod,Fintype.card_fin,site_card] at ht
  exact ht

def pad (A : Fin m → Point → Prop) (x : Node) := ∀ i : Fin m, i.val = x.1 → A i x.2

@[simp] theorem pad_at {A : Fin m → Point → Prop} {j : Fin m} {u : Point} :
    pad A (j.val,u) ↔ A j u := ⟨fun h => h j rfl,fun h i hi => (Fin.ext hi : i = j).symm ▸ h⟩

theorem from_apart (hb : 0 < b) (hd : 0 ≤ D) (he : 0 < ε) (hs : ε ≤ 1)
    (ht : (b:ℝ)^6 * ε ≤ 1) {q : Ω → Fin m → Point → Prop}
    (h : ∀ V, Scatter b n r V → Apart m V →
      P.event (absent (fun ω => pad (q ω)) V) ≤ D * (ε^8192)^V.card) :
    Scarcity b n r P (fun ω => pad (q ω)) D (ε^3) := by
  refine ⟨hb,hd,by positivity,?_⟩
  intro U hu
  by_cases hr : spanTime m U
  swap
  · unfold spanTime at hr
    push Not at hr
    obtain ⟨x,hx,hx'⟩ := hr
    rw [Atlas.event_none (fun ω hh => hh x hx (fun i hi => by omega)),mul_zero]
    positivity
  obtain ⟨V,hv,hf,hk⟩ := select_apart hr
  have hh : P.event (absent (fun ω => pad (q ω)) U) ≤ D*(ε^5)^U.card := by
    refine le_trans (P.event_mono (B := absent (fun ω => pad (q ω)) V)
      (fun _ _ h' X hX => h' X (hv hX))) ((h _ (hu.mono hv) hf).trans ?_)
    apply mul_le_mul_of_nonneg_left _ hd
    rw [← pow_mul,← pow_mul]
    exact pow_le_pow_of_le_one he.le hs (by omega)
  refine le_trans (mul_le_mul_of_nonneg_left hh (by positivity)) ?_
  rw [mul_left_comm,← mul_pow]
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ _) hd
  have h₁ : (b:ℝ)^8 ≤ (b^6:ℝ)^2 := by
    rw [← pow_mul]; exact pow_le_pow_right₀ (by exact_mod_cast hb) (by decide)
  refine (mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ ε^5)).trans ?_
  rw [show 5 = 2+3 from rfl,pow_add,← mul_assoc,← mul_pow]
  exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ (by positivity) ht)

theorem two_causes {check : Ω → Node → Prop} {Q R : Ω → Node → Prop}
    (he : 0 < ε) (hs : ε ≤ 1/2)
    (hq : ∀ V ⊆ U, P.event (absent Q V) ≤ (ε^32768)^V.card)
    (hr : ∀ V ⊆ U, P.event (absent R V) ≤ (ε^32768)^V.card)
    (hc : ∀ ω ∈ P.dom, ∀ X ∈ U, Q ω X → R ω X → check ω X) :
    P.event (absent check U) ≤ (ε^8192)^U.card := by
  let e := fun V ω => absent Q V ω ∧ absent R (U \ V) ω
  have h : P.event (absent check U) ≤ ∑ V ∈ U.powerset, P.event (e V) := by
    apply P.event_union _ e
    intro ω hω h'
    refine ⟨U.filter fun X => ¬Q ω X,mem_powerset.mpr (filter_subset _ _),
      fun _ hx => (mem_filter.mp hx).2,?_⟩
    intro X hx hr'
    obtain ⟨hx,hh⟩ := mem_sdiff.mp hx
    exact h' X hx (hc ω hω X hx (by_contra fun hn => hh (mem_filter.mpr ⟨hx,hn⟩)) hr')
  have ht (V) (hv : V ∈ U.powerset) : P.event (e V) ≤ (ε^16384)^U.card := by
    have hv' := mem_powerset.mp hv
    by_cases hl : U.card ≤ 2*V.card
    · refine le_trans (P.event_mono (B := absent Q V) (fun _ _ he => he.1))
        ((hq V hv').trans ?_)
      rw [← pow_mul,← pow_mul]
      exact pow_le_pow_of_le_one he.le (by linarith) (by omega)
    refine le_trans (P.event_mono (B := absent R (U \ V)) (fun _ _ he => he.2))
      ((hr _ sdiff_subset).trans ?_)
    rw [← pow_mul,← pow_mul,card_sdiff_of_subset hv']
    exact pow_le_pow_of_le_one he.le (by linarith) (by omega)
  refine h.trans ((sum_le_sum ht).trans ?_)
  rw [sum_const,nsmul_eq_mul,card_powerset,Nat.cast_pow,Nat.cast_ofNat,← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  rw [show 16384 = 8192 + 8192 from rfl,pow_add,← mul_assoc]
  have hε : ε^8192 ≤ ε := pow_le_of_le_one he.le (by linarith) (by decide)
  exact mul_le_of_le_one_left (by positivity) (by linarith)

end Mott.Cylinder
