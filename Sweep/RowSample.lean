module

public import Sweep.RowChain
public import Winding.ChainBound

/-! # Sampling two inner sections at a common spatial offset -/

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



variable {i₀ : Fin (M+1)} {l j : ℕ} {Q : Toss ι → Point → ℝ}
  {centres : Site t → Point → Point}


def filled (F : Atlas ι p N M H) (ℓ : Layout H) (A : Point → Prop)
    (i₀ : Fin (M+1)) (z : Port p N M) (c : Toss ι)
    (f : Point → Point) (X : Point) :=
  ℓ.useful A X → ¬missing F ℓ.B i₀ z f X c

def samples (F : Atlas ι p N M H) (ℓ : Layout H) (A : Point → Prop)
    (i₀ : Fin (M+1)) (z : Port p N M) (c : Toss ι)
    (l j : ℕ) (η : ℝ) (w : BoxDraw ℓ l j) (f : Point → Point) :=
  gridAvg ℓ l j w (fun X => flag (¬filled F ℓ A i₀ z c f X)) ≤ 2*η

variable {Q₀ : Toss ι → Prop}

omit [Fintype ι] in
theorem Quota.twice (d : Quota ℓ M t k m ε ζ η) (h : Climb ℓ g u Z₀ L)
    (hw : 4*m ≤ 2^(8*u)) (w : BoxDraw ℓ (212*u) (fine u))
    (hn : ¬lostHalf ℓ (grid ℓ (212*u) (fine u) w) A) (f : Point → Point)
    (hf : ∀ X, Deep H (36*ℓ.B) X (f X)) {P₀ : Weighted (Toss ι)}
    (he : ∀ ω, Q₀ ω → samples F ℓ A i₀ z ω (212*u) (fine u) η w f) :
    ∃ U V, Anchors ℓ A M (ε^5) U V f ∧
      (1/2:ℝ)^ℓ.capacity * P₀.event Q₀ ≤ P₀.event (fun ω =>
        Q₀ ω ∧ belongs F z (bothPosts F ℓ.B U f i₀) ω) := by
  let T := grid ℓ (212*u) (fine u) w
  let V := keep ℓ T A
  have hs : V ⊆ T := filter_subset _ _
  have hh : (T.card:ℝ) ≤ 2*(V.card:ℝ) := by exact_mod_cast le_of_not_gt hn
  have hp : 0 < (T.card:ℝ) := by unfold T; rw [grid_size]; exact_mod_cast Fintype.card_pos
  have ht := d.rate
  have hl : 2*(4*η) ≤ 1 := by
    have hi : (1:ℝ) ≤ k := by exact_mod_cast d.size
    linarith only [mul_le_mul_of_nonneg_right hi ht.le,d.power,ht]
  let test X ω := filled F ℓ A i₀ z ω f X
  have hx (ω) (hω : Q₀ ω) : ∑ X ∈ V, flag (¬test X ω) ≤ V.card*(4*η) := by
    have hm := he ω hω
    rw [samples,grid_sum,div_le_iff₀ hp] at hm
    refine (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => flag_nonneg _)).trans (hm.trans ?_)
    change 2*η*(T.card:ℝ) ≤ V.card*(4*η)
    linarith only [mul_le_mul_of_nonneg_left hh ht.le]
  obtain ⟨h₁,h₂⟩ := d.reserve h hw w hn
  obtain ⟨U,hu,he',hj⟩ := select_many (P := P₀) _ h₁ (by positivity) hl hx
  have hg := Sparse.mono (grid_light h w) hs
  have hb (X) (hx : X ∈ V) : ℓ.useful A X := (mem_filter.mp hx).2
  refine ⟨U,V,⟨d.width,Sparse.mono hg hu,hg,fun X hx => hb X (hu hx),hb,
    fun X _ => hf X,d.fees he' h₂⟩,?_⟩
  rw [show 2*(4*η) = 8*η by ring] at hj
  exact (mul_le_mul_of_nonneg_right (repeat_select ht.le d.power ℓ.capacity)
    (P₀.event_nonneg _)).trans (hj.trans (P₀.event_mono (fun _ _ hh =>
      ⟨hh.1,on_both.mpr fun X hX => hh.2 X hX (hb _ (hu hX))⟩)))

end Mott.Wind

