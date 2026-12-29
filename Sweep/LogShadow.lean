module

public import Sweep.LogBrackets

/-! # The cost of absorbing only on the sampled tiles -/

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


set_option exponentiation.threshold 4096

def shadowFee (H M : ℕ) := (M+2)*(2*((M+1)*H^3))

def logFee (H M b : ℕ) := 1024 * shadowFee H M * capPrice b * (6*b)^3

theorem logFee_pos (h : 0 < H) (M : ℕ) (hb : 0 < b) : 0 < logFee H M b := by
  unfold logFee shadowFee capPrice; positivity

def TightPins (ℓ : Layout H) (M : ℕ) {N p : ℕ} (P : Finset (Port p N M)) :=
  OnCuts P ∧ P.card ≤ 2*((M+1)*H^3*ℓ.capacity)

namespace Strip
variable (h : F.Strip ℓ A u σ C S ε)
include h

theorem tight_pins : ∃ P : Finset (Port p N M), TightPins ℓ M P ∧
    (ℓ.occupied A → F.InteriorAvoid ℓ (ℓ.useful A) ε P) := by
  obtain ⟨G,e,he,hg⟩ := h.dual
  let P := F.smallPins ℓ A ∪ (G.smallPins ℓ A).image e.symm
  have hp : OnCuts P := union_cuts cutoff (he.symm.cuts cutoff)
  refine ⟨P,⟨hp,?_⟩,fun ho => paired_avoid h.costs ho.seed h.slack he h.season hg ?_ hp⟩
  · unfold P
    rw [two_mul]
    exact (card_union_le _ _).trans (Nat.add_le_add
      (F.small_size _ _)
      (card_image_le.trans (G.small_size _ _)))
  refine ⟨subset_union_left,fun z hz => ?_⟩
  exact mem_image.mpr ⟨_,mem_union_right _ (mem_image_of_mem (e.symm) hz),by simp⟩


theorem log_compensate (hp : TightPins ℓ M P) (ht : 0 < t) (c : Toss ι) :
    (ℓ.whole L).eval (F.compensation u P t c) ≤
      (↑(t*(shadowFee H M*ℓ.capacity):ℕ):ℝ) / ℓ.space := by
  refine le_trans (h.zone.labels (sectionAt (0,0)) _ u)
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr ?_) ℓ.space_pos.le)
  have ht' : t*(M+1)+1 ≤ t*(M+2) := by rw [Nat.mul_succ t (M+1)]; omega
  exact (shadow_size _ _ _).trans ((Nat.mul_le_mul ht' hp.2).trans_eq
    (by unfold shadowFee; ring))

theorem log_scarce (hw : 2048*ℓ.B ≤ H) (ht : 0 < t) (hl : l ≤ ℓ.d) :
    (fair ι).law.eval (fun c => (unif (ℓ.Index l)).eval (fun i =>
      1 - Tip.density (u,σ c) t (ℓ.area L l i))) ≤
      ℓ.vacancy A 0 + ε + 1/128 + (↑(t*(shadowFee H M*ℓ.capacity):ℕ):ℝ) / ℓ.space := by
  obtain ⟨P,hp,ha⟩ := h.tight_pins
  have he := h.group_mean hp.1 ha hw t
  have hf := (fair ι).law.eval_upper (fair ι).total (fun c _ => h.log_compensate hp ht c)
  have hg : (fair ι).law.eval (fun c =>
      1 - (ℓ.whole L).eval (Tip.member (u,σ c) t)) ≤
      ℓ.vacancy A 0 + ε + 1/128 + (↑(t*(shadowFee H M*ℓ.capacity):ℕ):ℝ) / ℓ.space := by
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
theorem Atlas.StripPanel.log_scarce (B : StripPanel ℓ N M C S ε D Q)
    (hw : 2048*ℓ.B ≤ H) (hl : l ≤ ℓ.d) {t : ℕ} (ht : 0 < t) :
    scarcity (Q.paired (unif (ℓ.Index l))) t (ℓ.area L l) ≤
      ℓ.risk 0 D (ε^15) + ε + 1/128 + (↑(t*(shadowFee H M*ℓ.capacity):ℕ):ℝ) / ℓ.space := by
  rw [scarcity,Weighted.paired_eval]
  refine (B.apply _ (fun A => ℓ.vacancy A 0 + ε + 1/128 + (↑(t*(shadowFee H M*ℓ.capacity):ℕ):ℝ) / ℓ.space)
    (fun _ {_} _ _ {_} {_} {_} h => h.log_scarce hw ht hl)).trans ?_
  rw [Weighted.eval_add,Weighted.eval_add,Weighted.eval_add,
    Weighted.const_eval _ B.mass,Weighted.const_eval _ B.mass,Weighted.const_eval _ B.mass]
  exact add_le_add_left (add_le_add_left (add_le_add_left (B.fraction _ (Nat.zero_le _)) _) _) _

end Mott

