module

public import Sweep.Survivor

/-! # Control of low mass in any relative subcube -/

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
variable {Z : ℝ}

theorem participation (hp' : OnCuts P) (hx : ℓ.held A k X) (hr : ready ℓ.b (F.strip_fitTest ℓ (ℓ.useful A) P c) k X)
    (hk : k ≤ ℓ.d) (t : ℕ) :
    let W := boxLaw L (ℓ.sideAt k) X
    1 ≤ (H:ℝ)^3*2^k * (Tip.density (u,σ c) t W + W.eval (F.compensation u P t c)) := by
  let g := fun s => Tip.member (u,σ c) t s + F.compensation u P t c s
  have hn (s) : 0 ≤ g s := add_nonneg (flag_nonneg _) (flag_nonneg _)
  have hu : meet (ℓ.held A) (ready ℓ.b (F.strip_fitTest ℓ (ℓ.useful A) P c)) k X := ⟨hx,hr⟩
  have hl : Layered ℓ.b ℓ.d (meet (ℓ.held A) (ready ℓ.b (F.strip_fitTest ℓ (ℓ.useful A) P c))) :=
    layer_pair ℓ.base_pos _ _ _ _
  have ha (Y) (hy : meet (ℓ.held A) (ready ℓ.b (F.strip_fitTest ℓ (ℓ.useful A) P c)) 0 Y) :
      1 ≤ ∑ y ∈ tiles H Y, g (wrap L y) :=
    h.registered hp' (spine_zero.mp hy.1) (ready_zero.mp hy.2) t
  have hh := hl.population ℓ.scale.wide ℓ.width (fun y => hn (wrap L y)) ha hk hu
  dsimp only [Tip.density]
  rw [← Weighted.eval_add,boxLaw_eval,← mul_div_assoc,
    le_div_iff₀ (by have := ℓ.side_pos k; positivity),one_mul]
  exact hh

theorem poor (hp' : OnCuts P) (hk : k ≤ ℓ.d) (hz : 0 < Z) (hl : 2*((H:ℝ)^3*2^k) ≤ Z)
    (X : Point) (t : ℕ) (c : Toss ι) :
    let W := boxLaw L (ℓ.sideAt k) X
    Tip.poor (u,σ c) t Z W ≤ flag (¬ℓ.held A k X) +
      flag (¬ready ℓ.b (F.strip_fitTest ℓ (ℓ.useful A) P c) k X) + Z * W.eval (F.compensation u P t c) := by
  let W := boxLaw L (ℓ.sideAt k) X
  have hn : 0 ≤ W.eval (F.compensation u P t c) :=
    W.eval_nonneg fun _ _ => flag_nonneg _
  have hn' := mul_nonneg hz.le hn
  have hp : Tip.poor (u,σ c) t Z W ≤ 1 := (flag_unit _).2
  dsimp only
  by_cases hx : ℓ.held A k X
  swap
  · rw [flag_one hx]
    exact hp.trans (le_add_of_le_of_nonneg (le_add_of_nonneg_right (flag_nonneg _)) hn')
  by_cases hr : ready ℓ.b (F.strip_fitTest ℓ (ℓ.useful A) P c) k X
  swap
  · rw [flag_one hr]
    exact hp.trans (le_add_of_le_of_nonneg (le_add_of_nonneg_left (flag_nonneg _)) hn')
  refine le_add_of_nonneg_of_le (add_nonneg (flag_nonneg _) (flag_nonneg _)) ?_
  by_cases he : Tip.density (u,σ c) t W < Z⁻¹
  swap
  · exact (flag_zero he).le.trans hn'
  have hh : 1 ≤ (H:ℝ)^3*2^k * (Tip.density (u,σ c) t W + W.eval (F.compensation u P t c)) :=
    h.participation hp' hx hr hk t
  have hc := mul_le_mul_of_nonneg_right hl
    (add_nonneg (Tip.density_pos (u,σ c) t W) hn)
  have ht := mul_lt_mul_of_pos_left he hz
  rw [mul_inv_cancel₀ hz.ne'] at ht
  refine hp.trans ?_
  change 1 ≤ Z * W.eval (F.compensation u P t c)
  linarith only [hh,hc,ht]

theorem poor_mean (hp' : OnCuts P) (ha : F.InteriorAvoid ℓ (ℓ.useful A) ε P) (hk : k ≤ ℓ.n) (hz : 0 < Z) (hl : 2*((H:ℝ)^3*2^k) ≤ Z)
    (X : Point) (t : ℕ) :
    let W := boxLaw L (ℓ.sideAt k) X
    (fair ι).law.eval (fun c => Tip.poor (u,σ c) t Z W) ≤ flag (¬ℓ.held A k X) +
      (ε^15)^(2^k) + Z * (fair ι).law.eval (fun c => W.eval (F.compensation u P t c)) := by
  have hh := (h.season.rare h.costs ha).one hk X
  rw [Weighted.event_flag,one_mul] at hh
  refine ((fair ι).law.eval_mono fun c _ => h.poor hp' (hk.trans ℓ.height) hz hl X t c).trans ?_
  rw [Weighted.eval_add,Weighted.eval_add,Weighted.eval_mul,Weighted.const_eval _ (fair ι).total]
  exact add_le_add_left (add_le_add_right hh _) _

theorem poorly
    (hl : l ≤ ℓ.d) (hk : k ≤ l) (hn : k ≤ ℓ.n)
    {Z : ℝ} (hz : 0 < Z) (hu : 2*((H:ℝ)^3*2^k) ≤ Z)
    (v : ℓ.Offset l k) (t : ℕ) :
    (fair ι).law.eval (fun c => (unif (ℓ.Index l)).eval fun i =>
      Tip.poor (u,σ c) t Z (ℓ.small L l k v i)) ≤
      ℓ.factor l k * ℓ.vacancy A k + (ε^15)^(2^k) +
      Z * (ℓ.factor l k * (2*(rush ℓ N M t / ℓ.space))) := by
  obtain ⟨P,hp,ha⟩ := h.universal_pins
  rw [Weighted.eval_swap]
  refine ((unif (ℓ.Index l)).eval_mono fun i _ =>
    h.poor_mean hp.1 ha hn hz hu (ℓ.sub l k i v) t).trans ?_
  rw [Weighted.eval_add,Weighted.eval_add,Weighted.const_eval _ (unif_total _),
    Weighted.eval_mul,Weighted.eval_swap (unif (ℓ.Index l)) (fair ι).law]
  refine add_le_add (add_le_add_left (h.zone.missed hl hk v A) _) ?_
  exact mul_le_mul_of_nonneg_left ((fair ι).law.eval_upper (fair ι).total
    (fun c _ => h.compensation_small hp t c hl hk v)) hz.le

end Strip
end Atlas
end Mott

