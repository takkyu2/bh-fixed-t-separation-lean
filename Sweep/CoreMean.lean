module

public import Sweep.Enrollment

/-! # Long-cycle mass from the deep part of every useful tile -/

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


theorem core_fraction (h : 2048*ℓ.B ≤ H) (hε : 0 ≤ ε) (he : ε ≤ 1) :
    1-ε-1/128 ≤ (((H-2*ℓ.B:ℕ):ℝ)^3 * (1-ε))/(H:ℝ)^3 := by
  have hp : 0 < (H:ℝ) := Nat.cast_pos.mpr ℓ.width
  have hb : 1023 * H ≤ 1024 * (H - 2*ℓ.B) := by omega
  have ha : (1023:ℝ)/1024 * H ≤ (↑(H - 2*ℓ.B:ℕ):ℝ) := by
    have : (1023:ℝ)*H ≤ 1024 * (↑(H - 2*ℓ.B:ℕ):ℝ) := by exact_mod_cast hb
    linarith
  rw [le_div_iff₀ (by positivity)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ha 3)
    (sub_nonneg.mpr he))
  rw [mul_pow,mul_right_comm]
  exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

namespace Strip
variable (h : F.Strip ℓ A u σ C S ε)
include h

theorem core_mean (hp : ℓ.occupied A → F.InteriorAvoid ℓ (ℓ.useful A) ε P)
    (hu : ℓ.useful A X) (hi : i ≠ 0) :
    (↑(H-2*ℓ.B:ℕ):ℝ)^3 * (1-ε) ≤ (fair ι).law.eval (fun c =>
      ∑ x ∈ ℓ.core X, flag (Live (F.machine.run c) P (F.mark i x))) := by
  rw [Weighted.eval_sum]
  have ht : (ℓ.core X).card = (H-2*ℓ.B)^3 := cube_size _ _
  refine le_trans (b := ∑ _x ∈ ℓ.core X, (1-ε)) (by
    rw [sum_const,ht,nsmul_eq_mul,Nat.cast_pow]) (sum_le_sum fun x hx => ?_)
  have he := (Layout.core_deep hx).owner
  have hl := h.live_bound hp (x := x) (by rwa [he]) hi
  let E := fun c => Live (F.machine.run c) P (F.mark i x)
  have h' : (fair ι).law.eval (fun c => 1 - flag (E c)) ≤ ε := by
    refine le_trans ((fair ι).law.eval_mono ?_) hl
    intro c _
    change 1-flag (E c) ≤ flag (¬ E c)
    unfold flag; split_ifs <;> norm_num
  rw [Weighted.eval_sub,Weighted.const_eval _ (fair ι).total] at h'
  exact sub_le_comm.mp h'

theorem tile_mean (hp : OnCuts P) (ha : ℓ.occupied A → F.InteriorAvoid ℓ (ℓ.useful A) ε P)
    (hw : 2048*ℓ.B ≤ H) (X : Point) (t : ℕ) :
    1-ε-1/128-flag (¬ℓ.useful A X) ≤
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
  exact (core_fraction hw h.costs.positive.le (h.costs.small.trans (by norm_num))).trans
    (div_le_div_of_nonneg_right hs (by positivity))

theorem group_mean (hp : OnCuts P) (ha : ℓ.occupied A → F.InteriorAvoid ℓ (ℓ.useful A) ε P)
    (hw : 2048*ℓ.B ≤ H) (t : ℕ) :
    1-ε-1/128-ℓ.vacancy A 0 ≤
      (fair ι).law.eval (fun c => (ℓ.whole L).eval (F.record u σ P t c)) := by
  have he := (ℓ.group 0).eval_mono (fun X _ => h.tile_mean hp ha hw X t)
  rw [Weighted.eval_sub,Weighted.const_eval _ (ℓ.group_total _),Weighted.eval_swap] at he
  have hl : (ℓ.group 0).eval (fun X => flag (¬ℓ.useful A X)) = ℓ.vacancy A 0 :=
    (ℓ.group 0).eval_congr fun _ _ => by rw [Layout.held,spine_zero]; rfl
  rw [hl] at he
  refine he.trans_eq ((fair ι).law.eval_congr fun c _ => ?_)
  rw [Layout.group,Weighted.push_eval,Layout.whole,← Layout.area_plot L (Nat.zero_le _)]
  simp only [Layout.area,Layout.sideAt,pow_zero,mul_one]

end Strip
end Atlas
end Mott

