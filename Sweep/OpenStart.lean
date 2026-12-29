module

public import Sweep.OpenPassage

/-! # Anchoring the first interior row and transporting its level to the last -/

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


variable {f : Point → Point} {V : Finset Point} {i₀ : Fin (M+1)}

def locatedPosts (F : Atlas ι p N M H) (B : ℕ) (U : Finset Point) (f : Point → Point)
    (i : Fin (M+1)) :=
  (U.biUnion fun X => cluster B (f X)).image (F.mark i)

theorem located_mono (hs : V ⊆ U) : locatedPosts F B V f i ⊆ locatedPosts F B U f i :=
  image_mono _ (biUnion_subset_biUnion_of_subset_left _ hs)

def bothPosts (F : Atlas ι p N M H) (B : ℕ) (U : Finset Point) (f : Point → Point)
    (i : Fin (M+1)) :=
  locatedPosts F B U f i ∪ locatedPosts F B U f (-i)

theorem both_on : OnCuts (bothPosts F B U f i) := by
  intro z hz
  rcases mem_union.mp hz with h|h <;> obtain ⟨w,_,rfl⟩ := mem_image.mp h <;> rfl

variable [Fintype ι] (I : Current Y F.machine P c)

theorem OpenFrame.start (h : OpenFrame F ℓ Y P c G) (hi : i₀ ≠ 0) (hh : ℓ.trace G X)
    (hx : Deep H (36*ℓ.B) X x)
    (hp : ∀ y ∈ cluster ℓ.B x, F.mark i₀ y ∈ P ∧ F.mark i₀ y ∉ Y.starts) :
    ∃ y, parent H y = X ∧ F.sampleAt ℓ Y P c G i₀ y ∧ F.value I i₀ y = 0 := by
  have hn : ¬ cluster ℓ.B x ⊆ F.lost Y P c i₀ ℓ.B x := by
    intro hs
    have hh := (card_le_card hs).trans (h.usable i₀ hi hh hx)
    rw [cluster_card] at hh
    have := ℓ.room; omega
  obtain ⟨y,hy,he⟩ := not_subset.mp hn
  have hv := cluster_near hy
  have hd := hx.shift hv (d := 32*ℓ.B) (by omega)
  have hk : F.stays Y P c i₀ y := by_contra fun ht => he
    (mem_filter.mpr ⟨mem_ball.mpr (hv.mono (by omega)),ht⟩)
  refine ⟨y,hd.owner,⟨by rwa [hd.owner],hd.safe hh.bottom,hk⟩,?_⟩
  rw [Atlas.value,I.pin (hp y hy).1,flag_zero (hp y hy).2]

theorem OpenFrame.initial (h : OpenFrame F ℓ Y P c G) (hi : i₀ ≠ 0) (hs : ℓ.light 1 U id)
    (hu : ∀ X ∈ U, ℓ.trace G X) (hf : ∀ X ∈ U, Deep H (36*ℓ.B) X (f X))
    (hp : locatedPosts F ℓ.B U f i₀ ⊆ P) (ht : Disjoint Y.starts (locatedPosts F ℓ.B U f i₀))
    (hq : 0 ≤ q) (hd : 2*ℓ.cost*Y.starts.card < U.card*q^2) :
    levelAt I ℓ G i₀ ≤ q := by
  have hh (X) (hX : X ∈ U) (y) (hy : y ∈ cluster ℓ.B (f X)) :
      F.mark i₀ y ∈ P ∧ F.mark i₀ y ∉ Y.starts := by
    have hi : F.mark i₀ y ∈ locatedPosts F ℓ.B U f i₀ :=
      mem_image_of_mem _ (mem_biUnion.mpr ⟨X,hX,hy⟩)
    exact ⟨hp hi,disjoint_right.mp ht hi⟩
  choose! g hg using fun X hX => h.start I hi (hu X hX) (hf X hX) (hh X hX)
  have hi' : ℓ.light 1 U (parent H ∘ g) := Sparse.congr hs fun X hX => (hg X hX).1
  have he := h.deviation I hi zero_le_one hi' fun X hX => (hg X hX).2.1
  have he' (X) (hX : X ∈ U) :
      (F.value I i₀ (g X) - levelAt I ℓ G i₀)^2 = (levelAt I ℓ G i₀)^2 := by simp [(hg X hX).2.2]
  rw [sum_congr rfl he',sum_const,nsmul_eq_mul,mul_one] at he
  by_contra! hn
  have hh' := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq hn.le 2)
    (Nat.cast_nonneg (α := ℝ) U.card)
  linarith only [hd,he,hh',mul_le_mul_of_nonneg_left (one_row I i₀) ℓ.nonneg]

theorem propagate_inside {g : Fin (M+1) → ℝ} (hq : 0 ≤ q) (h₀ : i₀.val = 1) (hi : g i₀ ≤ q)
    (hh : ∀ i, i ≠ 0 → finRotate _ i ≠ 0 → i ≠ Fin.last M →
      g (finRotate _ i) - g i ≤ allowanceStep M q) (i : Fin (M+1)) (hi₀ : i ≠ 0) :
    g i ≤ 2*q := by
  have hp : 0 ≤ allowanceStep M q := by unfold allowanceStep; positivity
  have ha (j : Fin (M+1)) (hj : j ≠ 0) : g j ≤ q + j.val * allowanceStep M q := by
    induction j using Fin.induction with
    | zero => contradiction
    | succ j ih =>
      by_cases hj' : j.castSucc = 0
      · have he : j.succ = i₀ := by
          apply Fin.ext
          simp only [Fin.val_succ,h₀]
          have := congrArg Fin.val hj'
          simp at this; omega
        rw [he]
        exact hi.trans (le_add_of_nonneg_right (by positivity))
      have h' := hh j.castSucc hj' (by rwa [rotate_mid]) j.castSucc_ne_last
      rw [rotate_mid] at h'
      rw [Fin.val_succ,Nat.cast_add,Nat.cast_one]
      have hu := ih hj'
      rw [Fin.val_castSucc] at hu
      linarith only [hu,h']
  have hv := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr (Nat.le_of_lt i.isLt)) hp
  rw [Nat.cast_add,Nat.cast_one,allowanceStep,mul_div_cancel₀ _ (by positivity)] at hv
  unfold allowanceStep at ha
  linarith only [ha i hi₀,hv]

theorem OpenFrame.levels (h : OpenFrame F ℓ Y P c G) (hi : i₀.val = 1) (hh : 80*ℓ.B ≤ H)
    (hs : ℓ.light 1 U id) (hu : ∀ X ∈ U, ℓ.trace G X)
    (hf : ∀ X ∈ U, Deep H (36*ℓ.B) X (f X))
    (hp : locatedPosts F ℓ.B U f i₀ ⊆ P) (ht : Disjoint Y.starts (locatedPosts F ℓ.B U f i₀))
    (hs' : ℓ.light 1 V id) (hv : ∀ X ∈ V, ℓ.trace G X)
    (hq : 0 ≤ q) (hm : Y.starts.card ≤ ℓ.K * ℓ.capacity)
    {U₀ V₀ : Finset Point} (ha : ample ℓ M q U₀ V₀)
    (h₁ : U₀.card ≤ 2*U.card) (h₂ : V₀.card ≤ 2*V.card) :
    ∀ i, i ≠ 0 → levelAt I ℓ G i ≤ 2*q := by
  have hm' : (Y.starts.card:ℝ) ≤ (ℓ.K:ℝ)*ℓ.capacity := by exact_mod_cast hm
  have h₁' : (U₀.card:ℝ) ≤ 2*U.card := by exact_mod_cast h₁
  have h₂' : (V₀.card:ℝ) ≤ 2*V.card := by exact_mod_cast h₂
  have hn : i₀ ≠ 0 := by rintro rfl; simp at hi
  apply propagate_inside hq hi (h.initial I hn hs hu hf hp ht hq ?_)
  · intro i h₁ h₂ h₃
    apply h.increment I hh i h₁ h₂ h₃ hs' hv (show 0 ≤ allowanceStep M q by unfold allowanceStep; positivity)
    have hj := mul_le_mul_of_nonneg_right hm'
      (add_nonneg (travelFee_pos ℓ) (sq_nonneg (allowanceStep M q)))
    linarith only [ha.2,hj,mul_le_mul_of_nonneg_right h₂' (sq_nonneg (allowanceStep M q))]
  linarith only [ha.1,mul_le_mul_of_nonneg_left hm' ℓ.nonneg,
    mul_le_mul_of_nonneg_right h₁' (sq_nonneg q)]

end Mott.Wind

