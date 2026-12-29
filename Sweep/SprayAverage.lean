module

public import Sweep.SprayControl

/-! # Averaged occupation squares from a first moment of the color response -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott
set_option synthInstance.maxSize 512

variable {α : Type} [Fintype α] [DecidableEq α]

namespace Spray
variable {P Q R B : Finset α} {f : Perm α} {i x : α}

variable {w : α → ℝ} {t K η : ℝ}
namespace Fits
variable (h : Fits P w t K η)

omit [Fintype α] [DecidableEq α] in
theorem accounting {q a b z X : ℝ}
    (ht : 0 < t) (hk : 0 ≤ K) (hx : 0 ≤ X) (he : 0 < η) (hu : η ≤ 1)
    (hi : 1 ≤ t*η) (hp : q ≤ t*η) (hp' : 0 ≤ q)
    (ha : 0 ≤ a) (ha' : a ≤ t*(K+1)) (hb : b ≤ X)
    (hz : t^2 * z ≤ 2 * (2*a*(t*b+q)+a)+2*q^2) :
    z ≤ 10*(K+1)*(X+η) := by
  have he' : t*b+q ≤ t*(X+η) := by
    rw [mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_left hb ht.le) hp
  have hf := mul_le_mul_of_nonneg_left he' (mul_nonneg zero_le_two ha)
  have hg := hf.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha' zero_le_two)
    (by positivity : 0 ≤ t * (X+η)))
  have hl : a ≤ t*(K+1)*(t*η) := ha'.trans (le_mul_of_one_le_right (by positivity) hi)
  have hw : q^2 ≤ t*(K+1)*(t*η) := by
    rw [sq]
    exact mul_le_mul (hp.trans (mul_le_mul_of_nonneg_left (by linarith only [hk,hu]) ht.le))
      hp hp' (by positivity)
  apply le_of_mul_le_mul_left _ (show 0 < t^2 by positivity)
  linarith only [hz,hg,hl,hw,show 0 ≤ t^2*(K+1)*X by positivity,
    show 0 ≤ t^2*(K+1)*η by positivity]

theorem average {Ω : Type} (Q : Weighted Ω) (hq : Q.total = 1)
    (G : Ω → Perm α) {X : ℝ} (hx : 0 ≤ X)
    (hb : h.draw.law.eval (fun y => Q.eval (fun ω => test w (G ω) y)) ≤ X) :
    Q.eval (fun ω => squares (group (G ω)) w) ≤ 10*(K+1)*(X+η) := by
  have hv := Q.eval_mono fun ω _ => h.discrepancy (G ω)
  rw [Weighted.eval_mul,Weighted.eval_add,Weighted.eval_mul,Weighted.eval_add,Weighted.eval_mul,
    Weighted.eval_add,Weighted.eval_mul,Weighted.const_eval _ hq,Weighted.const_eval _ hq,
    Weighted.const_eval _ hq] at hv
  rw [Q.eval_swap h.draw.law (fun ω => test w (G ω))] at hv
  exact accounting h.rate h.cap hx h.positive h.small h.amount h.forced (Nat.cast_nonneg _)
    (sum_nonneg fun i _ => (h.draw.bounds i).1) h.total_p hb hv

end Fits
end Spray
end Mott
