module

public import Sweep.Dye
public import Sweep.OrbitRows

/-! # Constancy of any local component indicator on each open row -/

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


def paints (F : Atlas ι p N M H) (A : Point → Prop) (P : Finset (Port p N M))
    (c : Toss ι) (f : Port p N M → ℝ) :=
  ∀ t x, A (parent H x) → DyeAt F.machine P c f (t,F.name x)

variable {f : Port p N M → ℝ}

theorem on_row (hf : F.paints A P c f)
    (ha : ∀ X, A X → F.OpenRow ℓ.B ℓ.K ℓ.a P c i X)
    (hx : Safe H (12*ℓ.B) A x) (hy : Near (ℓ.B/3) x y)
    (hk : F.stays (plain ∅) P c i x) (hk' : F.stays (plain ∅) P c i y) :
    f (F.mark i x) = f (F.mark i y) := by
  have hg := ℓ.gap
  have hs := ℓ.speed
  let X := parent H x
  have ht := ha X hx.center
  let _ : NeZero (3*H) := ⟨by omega⟩
  obtain ⟨u,hu,hux⟩ := venue_at ((mem_tiles (by omega : 0 < H)).mpr
    (rfl : parent H x = X)) ht.sound.pad
  obtain ⟨v,hvy,hv⟩ := venue_near hu (X := X) (y := y) (R := ℓ.B/3) (by rwa [hux]) (by omega)
  have hm (w) (hw : separation u w ≤ 8*ℓ.B) : Near (8*ℓ.B) x (venue H X w) :=
    hux ▸ Interior_near (X := X) hu hw (by omega)
  let D := (ball (8*ℓ.B) x).filter (F.dark P c i)
  let V := univ.filter fun w => venue H X w ∈ D
  have hv' : V.card+2 ≤ tolerance ℓ.K := by
    have hq : V.card ≤ D.card :=
      card_le_card_of_injOn (venue H X) (fun _ h' => (mem_filter.mp h').2) (venue_inj H X).injOn
    have hd : D.card ≤ 27*ℓ.K := quiet_bound (by omega) (by omega)
      (fun _ h => (ha _ h).sparse) (fun _ h => hx _ (h.mono (by omega)))
    unfold tolerance
    omega
  have hℓ (w) (hw : separation u w ≤ 8*ℓ.B) :
      w ∈ V ↔ ¬Live (F.machine.run c) P (cut N i,F.seats X w) := by
    simp only [V,D,mem_filter,mem_univ,true_and,mem_ball,hm w hw]
    rfl
  have hd' (t) (w) (hw : separation u w ≤ 9*ℓ.B) :
      DyeAt F.machine P c f (t,F.seats X w) := by
    apply hf
    exact hx _ ((show Near (9*ℓ.B) x (venue H X w) from hux ▸
      Interior_near (X := X) hu hw (by omega)).mono (by omega))
  have h₁ : Live (F.machine.run c) P (F.mark i (venue H X u)) := hux.symm ▸ hk.1
  have h₂ : Live (F.machine.run c) P (F.mark i (venue H X v)) := hvy.symm ▸ hk'.1
  have hc := ht.sound.view.fixed F.clock (ht.sound.speed i) ht.test
    (hu.mono (by omega)) (q := v) (by omega) h₁ h₂ hv' hℓ hd'
  change f (F.mark i (venue H X u)) = f (F.mark i (venue H X v)) at hc
  rwa [hux,hvy] at hc

theorem paint_terrain (hf : F.paints A P c f)
    (ha : ∀ X, A X → F.OpenRow ℓ.B ℓ.K ℓ.a P c i X) :
    Terrain H ℓ.B A (F.stays (plain ∅) P c i) (fun y => f (F.mark i y)) (fun _ => 0) 0 := by
  refine ⟨ℓ.speed,ℓ.gap,le_rfl,fun _ => le_rfl,?_,?_⟩
  · intro x hx
    exact survivor ((blank F ℓ).1.deleted' (blank F ℓ).2 ha
      (fun _ h => hx _ (h.mono (by omega)))) ℓ.room
  intro x y hx hy hk hk' _ _ _
  simp [on_row hf ha hx hy hk hk']

theorem single_light (ℓ : Layout H) (x : Point) :
    Sparse ℓ.b ℓ.d ℓ.σ 1 {x} (parent H ∘ id) := by
  intro k _ y
  have hh := ℓ.growth
  have he : (4:ℝ)^k ≤ (ℓ.σ^k)^2 := by
    rw [← pow_mul,Nat.mul_comm,pow_mul]
    exact pow_le_pow_left₀ (by norm_num) (by nlinarith) _
  rw [one_mul]
  refine le_trans ?_ he
  refine mul_le_of_le_one_right (by positivity) ?_
  exact Nat.cast_le_one.mpr ((card_filter_le _ _).trans_eq (card_singleton x))

def dyeLevel (F : Atlas ι p N M H) (ℓ : Layout H) (A : Point → Prop) (P : Finset (Port p N M))
    (c : Toss ι) (f : Port p N M → ℝ) (i : Fin (M+1)) :=
  meanLevel H ℓ.B ℓ.b ℓ.d ℓ.h (F.strip_forest ℓ A P c) (F.stays (plain ∅) P c i)
    (fun y => f (F.mark i y)) ℓ.o

theorem read_level (hf : F.paints (F.strip_forest ℓ A P c 0) P c f)
    (hi : i ≠ 0) (hx : F.sampleAt ℓ (plain ∅) P c (F.strip_forest ℓ A P c) i x) :
    f (F.mark i x) = F.dyeLevel ℓ A P c f i := by
  have h := paint_terrain hf (ℓ := ℓ) (fun _ h => strip_forest_fit h i hi)
  have hs := h.centered (o := ℓ.o) ℓ.side ℓ.scale ℓ.growth (ℓ.layer A _)
    zero_le_one (single_light ℓ x) (fun y hy => by rw [mem_singleton.mp hy]; exact hx)
    (D₀ := 0) (fun _ => by simp)
  simpa only [sum_singleton,id_eq,mul_zero,sq_nonpos_iff,sub_eq_zero,dyeLevel] using hs

end Atlas
end Mott
