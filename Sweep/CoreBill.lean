module

public import Sweep.CoreReturns
public import Mott.Gather

/-! # A reservoir comparison for shifted probes in a proper subinterval -/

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


variable {j : ℕ} {D : ℝ}
open Samplers

omit [Fintype ι] [NeZero p] in
theorem move_sample (f : Perm (Port p N M)) (P : Finset (Port p N M)) :
    ∃ E : Finset (Port p N M), E.card = P.card ∧ ∀ T : Finset (Port p N M),
      (returns f (T ∪ E) T : ℝ) =
        returns f (T.image (⇑(f ^ (N+1))) ∪ P) (T.image (⇑(f ^ (N+1)))) := by
  let a := f ^ (N+1)
  let E := P.image a.symm
  refine ⟨E,card_image_of_injective _ a.symm.injective,fun T => ?_⟩
  have he : E.image a = P := by simp [E,image_image]
  have hc (z) : a (f z) = f (a z) := by
    rw [← Perm.mul_apply,← Perm.mul_apply,show a*f = f*a from (pow_succ f (N+1)).symm.trans (pow_succ' f (N+1))]
  have hh := returns_move (T := T) (P := T ∪ E) subset_union_left hc
  rw [image_union,he] at hh
  exact hh.symm

namespace Strip
variable (h : F.Strip ℓ A u σ C S ε)
include h

theorem sample_bill (hd : ℓ.Density l j) (hi : i.val = 1)
    (hD : 0 ≤ D) (hp : (p:ℝ) ≤ D * ℓ.space)
    (hP : P.card ≤ 2*((M+1)*H^3*ℓ.capacity)) (c : Toss ι) (t : ℕ) :
    let m : ℝ := Fintype.card (ℓ.Offset l j)
    let R := fun w => ℓ.innerDraw A u N i l j w
    m^2 * meetings (ℓ.area L l) t (u,σ c) ≤
      m * (unif (ℓ.Index l × Site (ℓ.sideAt j))).eval (fun w =>
        (returns (F.machine.run c) (R w ∪ P) (R w) : ℝ)) +
      (D*(2*absorberFactor H M)*m^2) * largest (σ c) +
      2*m^2*discarded (ℓ.area L l) (ℓ.gather A) := by
  obtain ⟨x,good,hx,hg,he,hm⟩ := h.shuffle hd hi c
  obtain ⟨U,hu,hU⟩ := move_sample (F.machine.run c) P
  have hp' : (p:ℝ) ≤ D * Fintype.card (ℓ.Offset l j) *
      Fintype.card (ℓ.Index l × Site (ℓ.sideAt j)) := by
    rw [mul_assoc,← Nat.cast_mul,ℓ.mass_card hd.fits hd.sub,Nat.cast_pow]
    exact hp
  have hu' : (U.card:ℝ) ≤ (2*absorberFactor H M)*Fintype.card (ℓ.Offset l j) := by
    rw [hu,hd.card,absorberFactor]
    exact_mod_cast hP.trans_eq (by rw [Nat.mul_assoc 2])
  have hh := hx.reservoir (q := (u,σ c)) hg (h.cycle c) hD hp' hu' t
  simp only [he,hU,hm] at hh
  exact hh

theorem coarse (hd : ℓ.Density l j) (hD : 0 ≤ D) (hp : (p:ℝ) ≤ D*ℓ.space) (t : ℕ) :
    (fair ι).law.eval (fun c => meetings (ℓ.area L l) t (u,σ c)) ≤
      ε^4 + D*(2*absorberFactor H M)*(fair ι).law.eval (fun c => largest (σ c)) +
      2*discarded (ℓ.area L l) (ℓ.gather A) := by
  let i : Fin (M+1) := ⟨1,by have := h.many_rows; omega⟩
  have hi : i.val = 1 := rfl
  obtain ⟨P,hP,hr⟩ := h.draw_pins hd hi
  let V := ℓ.Index l × Site (ℓ.sideAt j)
  have hmain := (fair ι).law.eval_mono fun c _ => h.sample_bill hd hi hD hp hP c t
  simp only [Weighted.eval_mul,Weighted.eval_add,Weighted.const_eval _ (fair ι).total] at hmain
  have hl := (unif V).eval_upper (unif_total V) fun w _ => hr w
  rw [Weighted.eval_swap] at hl
  have hu : (0:ℝ) < Fintype.card (ℓ.Offset l j) := by exact_mod_cast Fintype.card_pos
  apply le_of_mul_le_mul_left _ (pow_pos hu 2)
  linarith only [hmain,mul_le_mul_of_nonneg_left hl hu.le]

end Strip
end Atlas
end Mott

