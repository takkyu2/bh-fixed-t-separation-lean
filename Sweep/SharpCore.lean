module

public import Sweep.StripScarce
public import Sweep.CoreLoss

/-! # The fraction of missing sites at higher spatial resolution -/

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



def ThinRim (ℓ : Layout H) (δ : ℝ) := (6:ℝ) * ℓ.B ≤ δ*H

theorem ThinRim.nonneg {δ : ℝ} (hw : ThinRim ℓ δ) : 0 ≤ δ := by
  have hh : 0 < (H:ℝ) := Nat.cast_pos.mpr ℓ.width
  exact nonneg_of_mul_nonneg_left (le_trans (by positivity) hw) hh

theorem fine_fraction {δ : ℝ} (hw : ThinRim ℓ δ) (hε : 0 ≤ ε) :
    1-ε-δ ≤ (((H-2*ℓ.B:ℕ):ℝ)^3 * (1-ε))/(H:ℝ)^3 := by
  have hp : 0 < (H:ℝ) := Nat.cast_pos.mpr ℓ.width
  let a : ℝ := ↑(H-2*ℓ.B:ℕ)
  have ha : a ≤ H := Nat.cast_le.mpr (Nat.sub_le _ _)
  have he : (H:ℝ)-a = 2*ℓ.B := by
    unfold a
    rw [Nat.cast_sub (show 2*ℓ.B ≤ H by have := ℓ.gap; omega),Nat.cast_mul,Nat.cast_ofNat]
    ring
  have hb : (H:ℝ)^3 - a^3 ≤ δ*(H:ℝ)^3 := calc
    _ = (H-a)*((H:ℝ)^2 + H*a + a^2) := by ring
    _ ≤ (2*ℓ.B)*((H:ℝ)^2 + H*H + H^2) := by rw [he]; gcongr
    _ = (6*ℓ.B)*(H:ℝ)^2 := by ring
    _ ≤ (δ*H)*(H:ℝ)^2 := mul_le_mul_of_nonneg_right hw (by positivity)
    _ = _ := by ring
  rw [le_div_iff₀ (by positivity)]
  change _ ≤ a^3 * (1-ε)
  linarith only [hb,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ha 3) hε]

variable {δ : ℝ}

namespace Strip
variable (h : F.Strip ℓ A u σ C S ε)
include h

theorem thin_tile (hp : OnCuts P) (ha : ℓ.occupied A → F.InteriorAvoid ℓ (ℓ.useful A) ε P)
    (hw : ThinRim ℓ δ) (X : Point) (t : ℕ) :
    1-ε-δ-flag (¬ℓ.useful A X) ≤
      (fair ι).law.eval (fun c => (boxLaw L H X).eval (F.record u σ P t c)) := by
  by_cases hu : ℓ.useful A X
  swap
  · rw [flag_one hu]
    refine le_trans (b := (0:ℝ)) (by linarith [h.costs.positive,hw.nonneg]) ?_
    exact Weighted.eval_nonneg _ (fun _ _ =>
      Weighted.eval_nonneg _ (fun _ _ => record_nonneg _ _ _ _ _ _ _))
  rw [flag_zero (not_not.mpr hu),sub_zero]
  let i : Fin (M+1) := ⟨1,by have := h.many_rows; omega⟩
  have hi : i ≠ 0 := fun e => by have he := congrArg Fin.val e; simp [i] at he
  have hs := (h.core_mean ha hu hi).trans ((fair ι).law.eval_mono fun c _ =>
    h.tile hp hu i rfl c t)
  simp only [boxLaw_eval,Weighted.eval_div]
  exact (fine_fraction hw h.costs.positive.le).trans
    (div_le_div_of_nonneg_right hs (by positivity))

theorem thin_group (hp : OnCuts P) (ha : ℓ.occupied A → F.InteriorAvoid ℓ (ℓ.useful A) ε P)
    (hw : ThinRim ℓ δ) (t : ℕ) :
    1-ε-δ-ℓ.vacancy A 0 ≤
      (fair ι).law.eval (fun c => (ℓ.whole L).eval (F.record u σ P t c)) := by
  have he := (ℓ.group 0).eval_mono (fun X _ => h.thin_tile hp ha hw X t)
  rw [Weighted.eval_sub,Weighted.const_eval _ (ℓ.group_total _),Weighted.eval_swap] at he
  have hl : (ℓ.group 0).eval (fun X => flag (¬ℓ.useful A X)) = ℓ.vacancy A 0 :=
    (ℓ.group 0).eval_congr fun _ _ => by rw [Layout.held,spine_zero]; rfl
  rw [hl] at he
  refine he.trans_eq ((fair ι).law.eval_congr fun c _ => ?_)
  rw [Layout.group,Weighted.push_eval,Layout.whole,← Layout.area_plot L (Nat.zero_le _)]
  simp only [Layout.area,Layout.sideAt,pow_zero,mul_one]

theorem thin_scarce (hw : ThinRim ℓ δ) (t : ℕ) (hl : l ≤ ℓ.d) :
    (fair ι).law.eval (fun c => (unif (ℓ.Index l)).eval (fun i =>
      1 - Tip.density (u,σ c) t (ℓ.area L l i))) ≤
      ℓ.vacancy A 0 + ε + δ + 2*(rush ℓ N M t / ℓ.space) := by
  obtain ⟨P,hp,ha⟩ := h.pins
  have he := h.thin_group hp.1 ha hw t
  have hf := (fair ι).law.eval_upper (fair ι).total (fun c _ => h.compensate hp t c)
  have hg : (fair ι).law.eval (fun c =>
      1 - (ℓ.whole L).eval (Tip.member (u,σ c) t)) ≤
      ℓ.vacancy A 0 + ε + δ + 2*(rush ℓ N M t / ℓ.space) := by
    unfold record at he
    simp only [Weighted.eval_add] at he
    rw [Weighted.eval_sub,Weighted.const_eval _ (fair ι).total]
    linarith only [he,hf]
  refine le_trans ((fair ι).law.eval_mono fun c _ => le_of_eq ?_) hg
  rw [Weighted.eval_sub,Weighted.const_eval _ (unif_total _)]
  exact congrArg (1 - ·) (Layout.area_plot L hl _)

end Strip

namespace Layout
theorem zoned.thin_edge (hz : ℓ.zoned L) (hw : ThinRim ℓ δ) :
    (ℓ.whole L).eval (fun s => flag (¬ℓ.central s)) ≤ δ := by
  let f := fun s : Site L => flag (¬ℓ.central s)
  have hm (X : Point) (hx : X ∈ ℓ.nodes 0) : (boxLaw L H X).eval f ≤ δ := by
    have hp : X ∈ ℓ.blocks := by simpa only [nodes,Nat.sub_zero,blocks] using hx
    have hu (x : Point) (hh : x ∈ ℓ.core X) : f (wrap L x) = 0 := by
      have he := (core_deep hh).owner
      have ha : x ∈ ℓ.plot := plot_bottom.mpr (by rwa [he])
      apply flag_zero
      apply not_not.mpr
      rwa [central,hz.unwrap ha,he]
    have ht : ∑ x ∈ tiles H X, f (wrap L x) ≤ (H:ℝ)^3 - (↑(H-2*ℓ.B:ℕ):ℝ)^3 := by
      rw [← sum_sdiff (ℓ.core_tiles X),sum_eq_zero hu,add_zero]
      refine (sum_le_sum (fun x _ => (flag_unit _).2)).trans_eq ?_
      rw [sum_const,nsmul_eq_mul,mul_one,card_sdiff_of_subset (ℓ.core_tiles X),
        Nat.cast_sub (card_le_card (ℓ.core_tiles X)),tiles_card,
        show (ℓ.core X).card = (H-2*ℓ.B)^3 from cube_size _ _,Nat.cast_pow,Nat.cast_pow]
    have hh : 0 < (H:ℝ) := Nat.cast_pos.mpr ℓ.width
    have hc := fine_fraction hw (ε := 0) le_rfl
    rw [sub_zero,mul_one,le_div_iff₀ (by positivity)] at hc
    rw [boxLaw_eval,div_le_iff₀ (by positivity)]
    linarith only [ht,hc]
  change (ℓ.whole L).eval f ≤ _
  rw [whole,← area_plot L (Nat.zero_le _)]
  apply (unif _).eval_upper (unif_total _)
  intro i _
  simpa only [area,sideAt,pow_zero,mul_one] using hm _ (root_mem ℓ 0 i)

theorem zoned.thin_loss (hz : ℓ.zoned L) (hw : ThinRim ℓ δ)
    (hl : l ≤ ℓ.d) (A : Point → Prop) :
    Mott.discarded (ℓ.area L l) (ℓ.gather A) ≤
      ℓ.vacancy A 0 + ℓ.capacity / ((ℓ.b^ℓ.d:ℕ):ℝ)^3 + δ := by
  refine le_trans ?_ (add_le_add (hz.discarded hl A) (hz.thin_edge hw))
  rw [Mott.discarded,Mott.discarded,area_plot L hl,area_plot L hl,whole,← Weighted.eval_add]
  refine (ℓ.whole L).eval_mono fun s _ => ?_
  unfold gather flag
  split_ifs <;> norm_num; tauto

end Layout
end Atlas

open Atlas
variable {H p N M C S : ℕ} {ℓ : Layout H} [NeZero L] [NeZero p]
  {ε D δ : ℝ} {l : ℕ} {Q : Weighted (Tip (Site L) p)}

theorem Atlas.StripPanel.thin_scarce (B : StripPanel ℓ N M C S ε D Q)
    (hw : ThinRim ℓ δ) (hl : l ≤ ℓ.d) (t : ℕ) :
    scarcity (Q.paired (unif (ℓ.Index l))) t (ℓ.area L l) ≤
      ℓ.risk 0 D (ε^15) + ε + δ + 2*(rush ℓ N M t / ℓ.space) := by
  rw [scarcity,Weighted.paired_eval]
  refine (B.apply _ (fun A => ℓ.vacancy A 0 + ε + δ + 2*(rush ℓ N M t / ℓ.space))
    (fun _ {_} _ _ {_} {_} {_} h => h.thin_scarce hw t hl)).trans ?_
  rw [Weighted.eval_add,Weighted.eval_add,Weighted.eval_add,
    Weighted.const_eval _ B.mass,Weighted.const_eval _ B.mass,Weighted.const_eval _ B.mass]
  exact add_le_add_left (add_le_add_left (add_le_add_left (B.fraction _ (Nat.zero_le _)) _) _) _

end Mott

