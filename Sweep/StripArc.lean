module

public import Sweep.StripGather
public import Winding.ArcPanel

/-! # An arc estimate with a fixed family of physical pins -/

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
open Wind
namespace Strip
variable (h : F.Strip ℓ A u σ C S ε)
include h

theorem arc_bill (hd : ℓ.Density l j) (hi : i.val = 1)
    (hD : 0 ≤ D) (hp : (p:ℝ) ≤ D * ℓ.space)
    (hP : P.card ≤ 2*((M+1)*H^3*ℓ.capacity)) (c : Toss ι)
    (E : Finset (Fin p)) (t : ℕ) :
    let m : ℝ := Fintype.card (ℓ.Offset l j)
    let R := fun w => ℓ.innerDraw A u N i l j w
    m^2 * arcHits E (ℓ.area L l) (u,σ c) ≤
      2 * (m * (1+(unif (ℓ.Index l × Site (ℓ.sideAt j))).eval (fun w =>
        (returns (F.machine.run c) (R w ∪ P) (R w) : ℝ))) +
        D*m*(m*(((t:ℝ)+1)*(2*absorberFactor H M)/p + blindFraction E t (σ c)))) +
        2*m*(m*discarded (ℓ.area L l) (ℓ.gather A)) := by
  obtain ⟨x,good,hx,hg,he,hm⟩ := h.shuffle hd hi c
  obtain ⟨U,hu,hU⟩ := move_sample (F.machine.run c) P
  have hp' : (p:ℝ) ≤ D * Fintype.card (ℓ.Offset l j) *
      Fintype.card (ℓ.Index l × Site (ℓ.sideAt j)) := by
    rw [mul_assoc,← Nat.cast_mul,ℓ.mass_card hd.fits hd.sub,Nat.cast_pow]
    exact hp
  have hu' : (U.card:ℝ) ≤ (2*absorberFactor H M)*Fintype.card (ℓ.Offset l j) := by
    rw [hu,hd.card,absorberFactor]
    exact_mod_cast hP.trans_eq (by rw [Nat.mul_assoc 2])
  have hh := arc_sampled (q := (u,σ c)) F.clock hx hg hD hp' hu' c (h.period c) E t
  simp only [he,hU,hm] at hh
  exact hh

theorem arc_cond (hd : ℓ.Density l j) (hD : 0 ≤ D) (hp : (p:ℝ) ≤ D*ℓ.space)
    (E : Finset (Fin p)) (t : ℕ) :
    (fair ι).law.eval (fun c => arcHits E (ℓ.area L l) (u,σ c)) ≤
      2 * (1/(ℓ.capacity:ℝ) + ε^4 + D*(((t:ℝ)+1)*(2*absorberFactor H M)/p +
        (fair ι).law.eval (fun c => blindFraction E t (σ c))) +
        discarded (ℓ.area L l) (ℓ.gather A)) := by
  let i : Fin (M+1) := ⟨1,by have := h.many_rows; omega⟩
  have hi : i.val = 1 := rfl
  obtain ⟨P,hP,hr⟩ := h.draw_pins hd hi
  let V := ℓ.Index l × Site (ℓ.sideAt j)
  have he := (fair ι).law.eval_mono fun c _ => h.arc_bill hd hi hD hp hP c E t
  simp only [Weighted.eval_mul,Weighted.eval_add,Weighted.const_eval _ (fair ι).total,hd.card] at he
  have hu := (unif V).eval_upper (unif_total V) fun w _ => hr w
  rw [Weighted.eval_swap,hd.card] at hu
  have hm : (0:ℝ) < ℓ.capacity := Nat.cast_pos.mpr ℓ.cap
  apply le_of_mul_le_mul_left _ (pow_pos hm 2)
  refine he.trans ?_
  have hh := mul_le_mul_of_nonneg_left hu hm.le
  have hc' : (ℓ.capacity:ℝ)^2 * (1/(ℓ.capacity:ℝ)) = ℓ.capacity := by field_simp
  linarith only [hh,hc']

end Strip
end Atlas
end Mott

