module

public import Sweep.CoreBill
public import Sweep.StripScarce

/-! # Every quiet useful tile has a live interior representative -/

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


omit [Fintype ι] [NeZero p] in
theorem quiet_core (hq : F.quiet P c i ℓ.B ℓ.K X) :
    ∃ x ∈ ℓ.core X, Live (F.machine.run c) P (F.mark i x) := by
  let f := fun j : Fin (ℓ.K+1) => fun a => X a*H+ℓ.B+j.val
  have hinj : Function.Injective f := fun u v he =>
    Fin.ext (Nat.add_left_cancel (congrFun he 0))
  have hc (j) : f j ∈ ℓ.core X := by
    have ht := ℓ.room
    have hb := ℓ.gap
    apply cube_mem.mpr
    intro a
    unfold f
    omega
  let x := fun a => X a*H+ℓ.B
  by_contra! hn
  have hl := hq x
  have he : (univ.image f).card ≤ ℓ.K := by
    refine le_trans (card_le_card ?_) hl
    intro y hy
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    refine mem_filter.mpr ⟨mem_ball.mpr ?_,hn _ (hc j),(Layout.core_deep (hc j)).owner⟩
    intro a
    have ht := ℓ.room
    unfold x f
    omega
  rw [card_image_of_injective _ hinj,card_univ,Fintype.card_fin] at he
  omega

namespace Strip
variable (h : F.Strip ℓ A u σ C S ε)
include h

theorem universal_pins :
    ∃ P : Finset (Port p N M), LightPins ℓ M P ∧ F.InteriorAvoid ℓ (ℓ.useful A) ε P := by
  obtain ⟨P,hp,ha⟩ := h.pins
  refine ⟨P,hp,fun T ht hi hd => ?_⟩
  rcases eq_empty_or_nonempty T with rfl|⟨z,hz⟩
  · norm_num; exact ((fair ι).law.event_le _).trans_eq (fair ι).total
  exact ha ⟨_,ht.use z hz⟩ T ht hi hd

theorem registered (hp : OnCuts P) (hx : ℓ.useful A X)
    (hf : F.strip_fitTest ℓ (ℓ.useful A) P c X) (t : ℕ) :
    1 ≤ ∑ y ∈ tiles H X, F.record u σ P t c (wrap L y) := by
  let i : Fin (M+1) := ⟨1,by have := h.many_rows; omega⟩
  have hi : i ≠ 0 := fun e => by have he := congrArg Fin.val e; simp [i] at he
  obtain ⟨x,hx',hl⟩ := quiet_core (ℓ := ℓ) (hf hx i hi).sparse
  refine le_trans ?_ (h.tile hp hx i rfl c t)
  exact (flag_one hl).symm.le.trans (single_le_sum (fun y _ => flag_nonneg (Live (F.machine.run c) P (F.mark i y))) hx')

theorem compensation_small (hp : LightPins ℓ M P) (t : ℕ) (c : Toss ι)
    (hl : l ≤ ℓ.d) (hk : k ≤ l) (v : ℓ.Offset l k) :
    (unif (ℓ.Index l)).eval (fun i => (ℓ.small L l k v i).eval (F.compensation u P t c)) ≤
      ℓ.factor l k * (2*(rush ℓ N M t / ℓ.space)) :=
  (Layout.amplify L hl hk v (fun _ => flag_nonneg _)).trans
    (mul_le_mul_of_nonneg_left (h.compensate hp t c) (ℓ.factor_nonneg l k))

end Strip
end Atlas
end Mott

