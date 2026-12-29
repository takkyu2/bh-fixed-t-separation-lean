module

public import Sweep.CoreMean

/-! # Area-scale scarcity at any total exchange time -/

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


namespace Strip
variable (h : F.Strip ℓ A u σ C S ε)
include h

theorem compensate (hp : LightPins ℓ M P) (t : ℕ) (c : Toss ι) :
    (ℓ.whole L).eval (F.compensation u P t c) ≤
      2*(rush ℓ N M t / ℓ.space) := by
  rw [← mul_div_assoc]
  refine le_trans (h.zone.labels (sectionAt (0,0)) _ u)
    (div_le_div_of_nonneg_right ?_ ℓ.space_pos.le)
  exact_mod_cast shadow_bound (F := F) hp t c

theorem scarce (hw : 2048*ℓ.B ≤ H) (t : ℕ) (hl : l ≤ ℓ.d) :
    (fair ι).law.eval (fun c => (unif (ℓ.Index l)).eval (fun i =>
      1 - Tip.density (u,σ c) t (ℓ.area L l i))) ≤
      ℓ.vacancy A 0 + ε + 1/128 + 2*(rush ℓ N M t / ℓ.space) := by
  obtain ⟨P,hp,ha⟩ := h.pins
  have he := h.group_mean hp.1 ha hw t
  have hf := (fair ι).law.eval_upper (fair ι).total (fun c _ => h.compensate hp t c)
  have hg : (fair ι).law.eval (fun c =>
      1 - (ℓ.whole L).eval (Tip.member (u,σ c) t)) ≤
      ℓ.vacancy A 0 + ε + 1/128 + 2*(rush ℓ N M t / ℓ.space) := by
    unfold record at he
    simp only [Weighted.eval_add] at he
    rw [Weighted.eval_sub,Weighted.const_eval _ (fair ι).total]
    linarith only [he,hf]
  refine le_trans ((fair ι).law.eval_mono fun c _ => le_of_eq ?_) hg
  rw [Weighted.eval_sub,Weighted.const_eval _ (unif_total _)]
  exact congrArg (1 - ·) (Layout.area_plot L hl _)

end Strip
end Atlas

open Atlas
variable {H p N M C S : ℕ} {ℓ : Layout H} [NeZero L] [NeZero p]
  {ε D : ℝ} {l : ℕ} {Q : Weighted (Tip (Site L) p)}

theorem Atlas.StripPanel.scarce (B : StripPanel ℓ N M C S ε D Q)
    (hw : 2048*ℓ.B ≤ H) (hl : l ≤ ℓ.d) (t : ℕ) :
    scarcity (Q.paired (unif (ℓ.Index l))) t (ℓ.area L l) ≤
      ℓ.risk 0 D (ε^15) + ε + 1/128 + 2*(rush ℓ N M t / ℓ.space) := by
  rw [scarcity,Weighted.paired_eval]
  refine (B.apply _ (fun A => ℓ.vacancy A 0 + ε + 1/128 + 2*(rush ℓ N M t / ℓ.space))
    (fun _ {_} _ _ {_} {_} {_} h => h.scarce hw t hl)).trans ?_
  rw [Weighted.eval_add,Weighted.eval_add,Weighted.eval_add,
    Weighted.const_eval _ B.mass,Weighted.const_eval _ B.mass,Weighted.const_eval _ B.mass]
  exact add_le_add_left (add_le_add_left (add_le_add_left (B.fraction _ (Nat.zero_le _)) _) _) _

end Mott

