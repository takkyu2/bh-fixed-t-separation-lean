module

public import Sweep.LogShadow

/-! # Retaining the variable boundary loss on useful tiles -/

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


theorem core_budget (h : (ℓ.B:ℝ) ≤ ε*H) (he : ε ≤ 1/8) :
    1-ε-6*ε ≤ (((H-2*ℓ.B:ℕ):ℝ)^3 * (1-ε))/(H:ℝ)^3 := by
  have hp : 0 < (H:ℝ) := Nat.cast_pos.mpr ℓ.width
  have ha : (1-2*ε)*H ≤ (↑(H - 2*ℓ.B:ℕ):ℝ) := by
    have hm : 2*ℓ.B ≤ H := by
      have hm : (2:ℝ)*ℓ.B ≤ H := by nlinarith only [h,he,hp]
      exact_mod_cast hm
    rw [Nat.cast_sub hm,Nat.cast_mul,Nat.cast_ofNat]
    linarith only [h]
  have hb : 1-6*ε ≤ (1-2*ε)^3 := by
    linarith only [mul_nonneg (sq_nonneg ε) (show 0 ≤ 12-8*ε by linarith)]
  rw [le_div_iff₀ (by positivity)]
  have hd := mul_le_mul_of_nonneg_right hb (show 0 ≤ 1 - ε by linarith)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (mul_nonneg (by linarith) hp.le) ha 3) (by linarith))
  rw [mul_pow,mul_right_comm]
  exact mul_le_mul_of_nonneg_right (by linarith only [hd,sq_nonneg ε]) (by positivity)

namespace Strip
variable (h : F.Strip ℓ A u σ C S ε)
include h

theorem tile_budget (hp : OnCuts P) (ha : ℓ.occupied A → F.InteriorAvoid ℓ (ℓ.useful A) ε P)
    (hw : (ℓ.B:ℝ) ≤ ε*H) (X : Point) (t : ℕ) :
    1-ε-6*ε-flag (¬ℓ.useful A X) ≤
      (fair ι).law.eval (fun c => (boxLaw L H X).eval (F.record u σ P t c)) := by
  by_cases hu : ℓ.useful A X
  swap
  · rw [flag_one hu]
    refine le_trans (b := (0:ℝ)) (by linarith [h.costs.positive]) ?_
    exact Weighted.eval_nonneg _ (fun _ _ =>
      Weighted.eval_nonneg _ (fun _ _ => record_nonneg _ _ _ _ _ _ _))
  rw [flag_zero (not_not.mpr hu),sub_zero]
  let i : Fin (M+1) := ⟨1,by have := h.many_rows; omega⟩
  have hi : i ≠ 0 := fun e => by have he := congrArg Fin.val e; simp [i] at he
  have hs := (h.core_mean ha hu hi).trans ((fair ι).law.eval_mono fun c _ =>
    h.tile hp hu i rfl c t)
  simp only [boxLaw_eval,Weighted.eval_div]
  exact (core_budget hw h.costs.small).trans
    (div_le_div_of_nonneg_right hs (by positivity))

theorem group_budget (hp : OnCuts P) (ha : ℓ.occupied A → F.InteriorAvoid ℓ (ℓ.useful A) ε P)
    (hw : (ℓ.B:ℝ) ≤ ε*H) (t : ℕ) :
    1-ε-6*ε-ℓ.vacancy A 0 ≤
      (fair ι).law.eval (fun c => (ℓ.whole L).eval (F.record u σ P t c)) := by
  have he := (ℓ.group 0).eval_mono (fun X _ => h.tile_budget hp ha hw X t)
  rw [Weighted.eval_sub,Weighted.const_eval _ (ℓ.group_total _),Weighted.eval_swap] at he
  have hl : (ℓ.group 0).eval (fun X => flag (¬ℓ.useful A X)) = ℓ.vacancy A 0 :=
    (ℓ.group 0).eval_congr fun _ _ => by rw [Layout.held,spine_zero]; rfl
  rw [hl] at he
  refine he.trans_eq ((fair ι).law.eval_congr fun c _ => ?_)
  rw [Layout.group,Weighted.push_eval,Layout.whole,← Layout.area_plot L (Nat.zero_le _)]
  simp only [Layout.area,Layout.sideAt,pow_zero,mul_one]


theorem log_budget (hw : (ℓ.B:ℝ) ≤ ε*H) (ht : 0 < t) (hl : l ≤ ℓ.d) :
    (fair ι).law.eval (fun c => (unif (ℓ.Index l)).eval (fun i =>
      1 - Tip.density (u,σ c) t (ℓ.area L l i))) ≤
      ℓ.vacancy A 0 + ε + 6*ε + (↑(t*(shadowFee H M*ℓ.capacity):ℕ):ℝ) / ℓ.space := by
  obtain ⟨P,hp,ha⟩ := h.tight_pins
  have he := h.group_budget hp.1 ha hw t
  have hf := (fair ι).law.eval_upper (fair ι).total (fun c _ => h.log_compensate hp ht c)
  have hg : (fair ι).law.eval (fun c =>
      1 - (ℓ.whole L).eval (Tip.member (u,σ c) t)) ≤
      ℓ.vacancy A 0 + ε + 6*ε + (↑(t*(shadowFee H M*ℓ.capacity):ℕ):ℝ) / ℓ.space := by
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

set_option maxHeartbeats 600000 in
theorem Atlas.StripPanel.log_budget (B : StripPanel ℓ N M C S ε D Q)
    (hw : (ℓ.B:ℝ) ≤ ε*H) (hl : l ≤ ℓ.d) {t : ℕ} (ht : 0 < t) :
    scarcity (Q.paired (unif (ℓ.Index l))) t (ℓ.area L l) ≤
      ℓ.risk 0 D (ε^15) + ε + 6*ε + (↑(t*(shadowFee H M*ℓ.capacity):ℕ):ℝ) / ℓ.space := by
  rw [scarcity,Weighted.paired_eval]
  refine (B.apply _ (fun A => ℓ.vacancy A 0 + ε + 6*ε + (↑(t*(shadowFee H M*ℓ.capacity):ℕ):ℝ) / ℓ.space)
    (fun _ {_} _ _ {_} {_} {_} h => h.log_budget hw ht hl)).trans ?_
  rw [Weighted.eval_add,Weighted.eval_add,Weighted.eval_add,
    Weighted.const_eval _ B.mass,Weighted.const_eval _ B.mass,Weighted.const_eval _ B.mass]
  exact add_le_add_left (add_le_add_left (add_le_add_left (B.fraction _ (Nat.zero_le _)) _) _) _

end Mott
