module

public import Sweep.StripTransfer

/-! # Transport from a deep tile at row one back to the physical labels -/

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

variable {ℓ : Layout H} [Fintype ι] [NeZero L] [NeZero p]
  {ε : ℝ} {C : ℕ} {u : Occ (Site L) p} {σ : Toss ι → Wiring p} {s : Site L}

variable {t l : ℕ}


def Layout.core (ℓ : Layout H) (X : Point) :=
  cube (fun i => X i*H+ℓ.B) (H-2*ℓ.B)

theorem Layout.core_deep (hx : x ∈ ℓ.core X) : Deep H ℓ.B X x := by
  intro i
  have hh := ℓ.gap
  have he := cube_mem.mp hx i
  omega

def compensation (F : Atlas ι p N M H) (u : Occ (Site L) p)
    (P : Finset (Port p N M)) (t : ℕ) (c : Toss ι) (s : Site L) :=
  flag (number u s = 1 ∧ sectionAt (0,0) (resident u s) ∈
    shadow (F.machine.run c ^ (N+1)) (t*(M+1)) P)

def record (F : Atlas ι p N M H) (u : Occ (Site L) p) (σ : Toss ι → Wiring p)
    (P : Finset (Port p N M)) (t : ℕ) (c : Toss ι) (s : Site L) :=
  Tip.member (u,σ c) t s + F.compensation u P t c s

omit [Fintype ι] [NeZero L] in
theorem record_nonneg (F : Atlas ι p N M H) (u : Occ (Site L) p) (σ : Toss ι → Wiring p)
    (P : Finset (Port p N M)) (t : ℕ) (c : Toss ι) (s : Site L) :
    0 ≤ F.record u σ P t c s := add_nonneg (flag_nonneg _) (flag_nonneg _)

namespace Strip
variable (h : F.Strip ℓ A u σ C S ε)
include h

theorem enrolled (hp : OnCuts P) (hs : number u s = 1)
    (hl : Live (F.machine.run c) P (sectionAt (0,0) (resident u s))) (t : ℕ) :
    1 ≤ F.record u σ P t c s := by
  by_cases he : Long t (σ c) (resident u s)
  · exact le_add_of_le_of_nonneg (flag_one (a := Tip.Seen (u,σ c) s ∧ _) ⟨hs,he⟩).symm.le
      (flag_nonneg _)
  have hh := live_short (u := sectionAt (0,0)) (h.period c) (by positivity) hl (le_of_not_gt he)
  exact le_add_of_nonneg_of_le (flag_nonneg _) (flag_one ⟨hs,rows_light F hp t c rfl hh⟩).symm.le

theorem counted (hp : OnCuts P) (hu : ℓ.useful A X) (hx : x ∈ ℓ.core X)
    (hi : i.val = 1) (c : Toss ι) (t : ℕ) :
    ∃ y ∈ tiles H X, back (F.machine.run c) (F.mark i x) (N+1) = F.mark 0 y ∧
      flag (Live (F.machine.run c) P (F.mark i x)) ≤ F.record u σ P t c (wrap L y) := by
  have hd := Layout.core_deep hx
  obtain ⟨y,hy,he⟩ := h.interior (hd.owner.symm ▸ hu : ℓ.useful A (parent H x))
    (by rwa [hd.owner]) i hi c
  have hy' := hy.trans hd.owner
  refine ⟨y,(mem_tiles ℓ.width).mpr hy',he,?_⟩
  have hm : y ∈ ℓ.plot := Layout.plot_bottom.mpr (hy'.symm ▸ hu.1)
  have hs := h.only (wrap L y) (by rwa [h.zone.unwrap hm,hy'])
  by_cases hl : Live (F.machine.run c) P (F.mark i x)
  swap
  · rw [flag_zero hl]; exact record_nonneg _ _ _ _ _ _ _
  rw [flag_one hl]
  apply h.enrolled hp hs
  have hz : sectionAt (0,0) (resident u (wrap L y)) = F.mark 0 y := by rw [mark,h.name]; rfl
  rw [hz,← he]
  obtain ⟨q,hq,hq'⟩ := hl
  refine ⟨q,hq,?_⟩
  rw [back,show (F.machine.run c).symm = (F.machine.run c)⁻¹ from rfl,
    ← Perm.sameCycle_inv,Perm.sameCycle_pow_right,Perm.sameCycle_inv]
  exact hq'

theorem tile (hp : OnCuts P) (hu : ℓ.useful A X)
    (i : Fin (M+1)) (hi : i.val = 1) (c : Toss ι) (t : ℕ) :
    ∑ x ∈ ℓ.core X, flag (Live (F.machine.run c) P (F.mark i x)) ≤
      ∑ y ∈ tiles H X, F.record u σ P t c (wrap L y) := by
  choose! f hf hh hg using fun (a : Point) (ha : a ∈ ℓ.core X) =>
    h.counted (x := a) (i := i) hp hu ha hi c t
  have hinj : Set.InjOn f ↑(ℓ.core X) := by
    intro x hx y hy he
    have ha := back_injective (F.machine.run c) (N+1)
      ((hh x hx).trans ((congrArg (F.mark 0) he).trans (hh y hy).symm))
    have hs := h.season.sound X hu
    exact (hs.label (Layout.core_deep hx).mem i).1.symm.trans
      ((congrArg F.loc ha).trans (hs.label (Layout.core_deep hy).mem i).1)
  refine (sum_le_sum hg).trans ?_
  rw [← sum_image hinj (f := fun y => F.record u σ P t c (wrap L y))]
  exact sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr hf)
    (fun _ _ _ => record_nonneg _ _ _ _ _ _ _)

end Strip
end Atlas
end Mott

