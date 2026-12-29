module

public import Sweep.CrossPay

/-! # Fourth-order mixed pairs controlled by explicit geometric exception probabilities -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Wind.Resolvent
set_option synthInstance.maxSize 512

variable {α : Type} [Fintype α] {f g : Perm α} {x y z a b : α}
  {B P C : Finset α} {q d : α → ℝ}

variable {ι : Type} [Fintype ι] [DecidableEq ι] (D : Switches ι α)
  {i : ι} {c : Toss ι}


variable {d : Toss ι} {U : Finset α}

open Sweep.Chain
variable {L Q m : ℕ} [NeZero L] {s : α → Site L} {u : α → ℝ}

open Sweep.Current Sweep.Bose
variable {q₃ : Axis → α → ℝ} {R δ : ℝ} {j : Axis}

variable {ρ : ℝ} {F : ℕ}

variable {κ : ℝ}

open Spray
variable (S : Spray α) {J N t k n : ℕ} {r η : ℝ}


def openError (s : α → Site L) (Q m F : ℕ) := gross α ^ 2 *
  (blend ι S).event (fun a => ¬ openings D s Q m F (marks a.2) a.1)

theorem mixed_estimate (hb : D.Built) (hf : Embedded D s q₃) (hl : 8*m+3 ≤ L)
    (hs : Crowded s Q) (hQ : 1 ≤ Q)
    (hρ : (F:ℝ)*Q ≤ ρ*(L:ℝ)^3) (hp : 0 ≤ ρ)
    (j : Axis) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) (hR : 0 < R) (hL : R ≤ L)
    (hk : 0 < κ) (hκ : ρ + drainCost Q R δ ≤ κ) :
    let G := quartModes s q₃ R j hδ
    billCross D S G ≤ straightCost α L Q m R κ + (4*κ)*retainedFourth D S G +
      (14*κ)*billPower D S G + openError D S s Q m F := by
  intro G
  have hg : G.cap :=
    TestSet.cap_modes s (fun i z => (hf.2 i (fun _ => false) z).1) R j hδ hδ'
  have hh : billCross D S G ≤
      (blend ι S).eval fun a => crossCost D G s Q m F R κ (marks a.2) a.1 := by
    simp only [billCross,blend,Weighted.paired_eval]
    rw [Weighted.eval_swap,Weighted.eval_swap (fair ι).law]
    exact Weighted.eval_mono _ fun y _ => toll_all D hb hf hl hs hQ (marks y) hρ hp j hδ hδ' hR hL hκ
  refine hh.trans ((Weighted.eval_mono _ fun a _ => pay_all D G hg s Q m F R hk
    (marks a.2) a.1).trans_eq ?_)
  simp only [Weighted.eval_add,Weighted.eval_mul,blend_const]
  rw [openError,Weighted.event_flag]
  rfl

theorem mixed_absorb {a b e x y d z : ℝ} (hx : x ≤ 8*a + 44*d)
    (hy : y ≤ b + (4*κ)*x + (14*κ)*z + e) (hz : z ≤ d+y)
    (hk : 0 < κ) (hu : 14*κ ≤ 1/2) (hp : 0 ≤ y) :
    y ≤ 2*(b + (32*κ)*a + e) + (380*κ)*d := by
  linarith only [hy,mul_le_mul_of_nonneg_right hu hp,mul_le_mul_of_nonneg_left hx hk.le,
    mul_le_mul_of_nonneg_left hz hk.le]

def coarsePrice (α : Type) [Fintype α] (L Q m : ℕ) (R κ a e : ℝ) :=
  2*(straightCost α L Q m R κ + (32*κ)*a + e)

theorem mixed_control (hs : Covers D S) (hb : D.Built)
    (hr : ∀ z, S.p z = r) (hp : 0 < r) (hu : r ≤ 1/2) (hf : Embedded D s q₃)
    (hq : Crowded s Q) (ha : QuartSize L Q J N m t R δ) (j : Axis)
    (hρ : (F:ℝ)*Q ≤ ρ*(L:ℝ)^3) (h₀ : 0 ≤ ρ)
    (hk : 0 < κ) (hκ : ρ + drainCost Q R δ ≤ κ) (h₁ : 14*κ ≤ 1/2) :
    let G := quartModes s q₃ R j ha.nonneg
    let a := quartFee Q J m t L R δ (flow (q₃ j) univ) (chargeMass s q₃ univ)^2 +
      quartError D S r s Q m
    billCross D S G ≤ coarsePrice α L Q m R κ a (openError D S s Q m F) +
      (380*κ)*billDiag D S G := by
  intro G a
  obtain ⟨_,_,_,hm,hQ,_,_,hR,hL,_⟩ := ha.size
  have hh := quart_result D S hs hb hr hp hu hf hq ha j
  have hv := mixed_estimate D S hb hf hm hq hQ hρ h₀ j ha.nonneg ha.cap hR hL hk hκ
  exact mixed_absorb (hh.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (removed_bill D S G) (by norm_num)))) hv
    (power_bill D S G) hk h₁ (billCross_nn D S G)

end Mott.Wind.Resolvent
