module

public import Sweep.Shelter

/-! # A fresh two-row pin family in each chart overlap -/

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

def endRow (i : Fin (M+1)) (b : Bool) := if b then -i else i

theorem endRow_ne (hi : i.val = 1) (b : Bool) : endRow i b ≠ 0 := by
  have hn : i ≠ 0 := by rintro rfl; simp at hi
  cases b <;> simp [endRow,hn]

def missing (F : Atlas ι p N M H) (B : ℕ) (i : Fin (M+1)) (z : Port p N M)
    (f : Point → Point) (X : Point) (c : Toss ι) :=
  ¬∀ b : Bool, ∀ y ∈ cluster B (f X), (F.machine.run c).SameCycle z (F.mark (endRow i b) y)

def stockedEnds (F : Atlas ι p N M H) (B : ℕ) (i : Fin (M+1)) (z : Port p N M)
    (V : Finset Point) (f : Point → Point) (η : ℝ) (c : Toss ι) :=
  ∑ X ∈ V, flag (missing F B i z f X c) ≤ V.card*(4*η)

omit [Fintype ι] in
theorem on_both : belongs F z (bothPosts F B U f i₀) c ↔ ∀ X ∈ U, ¬missing F B i₀ z f X c := by
  constructor
  · intro h X hX hn
    refine hn fun b y hy => h _ ?_
    have ht : y ∈ U.biUnion (fun X => cluster B (f X)) := mem_biUnion.mpr ⟨_,hX,hy⟩
    cases b
    · exact mem_union_left _ (mem_image_of_mem _ ht)
    exact mem_union_right _ (mem_image_of_mem _ ht)
  intro h y hy
  rcases mem_union.mp hy with h'|h' <;>
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h' <;>
    obtain ⟨X,hX,hx⟩ := mem_biUnion.mp hx
  · exact not_not.mp (h X hX) false x hx
  exact not_not.mp (h X hX) true x hx

theorem Depot.release_ends (hd : Depot ℓ A m η V f) (d₀ : Quota ℓ M t k m ε ζ η)
    (hc : promised F ℓ A ε i₀ z D₀ ((1/4:ℝ)^ℓ.capacity)) :
    (fair ι).law.event (fun c => ¬D₀ c ∧ stockedEnds F ℓ.B i₀ z V f η c) ≤ (1/2:ℝ)^ℓ.capacity := by
  let E c := ¬D₀ c ∧ stockedEnds F ℓ.B i₀ z V f η c
  let G X c := ¬missing F ℓ.B i₀ z f X c
  have hw (c) (h : E c) : ∑ X ∈ V, flag (¬G X c) ≤ V.card*(4*η) := by
    simpa only [G,not_not,stockedEnds] using (show stockedEnds F ℓ.B i₀ z V f η c from h.2)
  have hk : 2*(k*ℓ.capacity) ≤ V.card :=
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ d₀.count)).trans hd.size
  have hp := d₀.rate
  obtain ⟨U,hu,hm,he⟩ := select_many (P := (fair ι).law) _ hk (by positivity)
    (by linarith only [d₀.power_small,hp]) hw
  have ha : Anchors ℓ A M (ε^5) U V f :=
    ⟨d₀.width,Sparse.mono hd.thin hu,hd.thin,fun _ hx => hd.usable _ (hu hx),hd.usable,
      fun _ hx => hd.core _ (hu hx),d₀.fees hm (by have := hd.size; omega)⟩
  rw [show 2*(4*η) = 8*η by ring] at he
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < (1/2:ℝ)^ℓ.capacity by positivity)
  rw [← mul_pow,show (1/2:ℝ)*(1/2) = 1/4 by norm_num]
  exact (mul_le_mul_of_nonneg_right (repeat_select hp.le d₀.power _)
    (Weighted.event_nonneg _ _)).trans (he.trans ((Weighted.event_mono _ (fun _ _ h =>
      ⟨h.1.1,on_both.mpr h.2⟩)).trans (hc _ _ _ ha)))

end Mott.Wind

