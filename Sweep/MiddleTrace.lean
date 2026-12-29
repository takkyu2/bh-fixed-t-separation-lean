module

public import Sweep.MiddlePanel
public import Sweep.FullPair

/-! # From a gap in one-particle survival to a canonical trace at unit filling -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott.Marked
set_option synthInstance.maxSize 512

open BoxGrid Atlas
variable {L H p J : ℕ} [NeZero L] {ℓ : Layout H}


open Chime
variable {h t r : ℝ} (P : MeshLaw (L^3) J (cubicRates L r) h t)
variable {κ N M C S i n u : ℕ} {D ε δ : ℝ}

theorem count_mean (a : ℕ) (s : Site L) :
    P.law.eval (fun q => count a s (place q.1) q.2) =
      traceMass (slice (L^3) h (cubicRates L r) t ^ J) a /
      symTrace (slice (L^3) h (cubicRates L r) t ^ J) := by
  have hk := (slice_anonymous (L^3) h t (cubicRates L r)).pow J
  rw [← local_global J a h t r s,← tips_total (P.pos J) hk,local_slot hk]
  change (tips (P.pos J)).unit.eval _ = _
  rw [Weighted.unit_eval]
  simp only [Weighted.eval, tips, Fintype.sum_prod_type]

theorem middle_trace (A : StackPanel ℓ κ N M C S ε D P.law)
    (hp : ((L^3:ℕ):ℝ) ≤ coverCost ℓ.b * ℓ.space)
    (hb : Bands ℓ i u) (hi : κ+1 ≤ ℓ.b^i) (hn : 8*(u+1) ≤ n)
    (hm : 0 < u) (hd : 0 ≤ δ) (hq : ℓ.cost*2 ≤ u*δ^2)
    {a : ℕ} (ha : 0 < a) {B : ℝ} (hB : 0 < B) (k : ℕ) :
    traceMass (slice (L^3) h (cubicRates L r) t ^ J) a /
        symTrace (slice (L^3) h (cubicRates L r) t ^ J) -
      traceMass (slice (L^3) h (cubicRates L r) t ^ J) k /
        symTrace (slice (L^3) h (cubicRates L r) t ^ J) ≤
      B * (δ + ℓ.noise i n (ε^3) +
        (ℓ.fringe i n + ℓ.bulk i n * ℓ.risk i D (ε^3))) +
      (↑(2*(κ+1)^2*rush ℓ N M k:ℕ):ℝ) / ℓ.space +
      loadFee (radius ℓ i n) a B * (33*coverCost ℓ.b) := by
  have hh := A.middle hb hi hn hm hd hq ha hB k
  rw [Weighted.eval_sub,Weighted.eval_mul,Weighted.eval_swap] at hh
  simp_rw [Weighted.eval_sub P.law,count_mean,Weighted.const_eval _ (ℓ.whole_total L)] at hh
  refine (sub_le_iff_le_add.mp hh).trans (add_le_add_right ?_ _)
  have hu : 0 ≤ loadFee (radius ℓ i n) a B := by unfold loadFee; positivity
  have hw := ℓ.space_pos
  rw [div_mul_eq_mul_div,div_le_iff₀ hw,mul_assoc, mul_assoc (33:ℝ)]
  exact mul_le_mul_of_nonneg_left (P.square_load.trans
    (mul_le_mul_of_nonneg_left hp (by norm_num))) hu

end Mott.Marked

