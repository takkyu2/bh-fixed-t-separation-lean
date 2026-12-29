module

public import Sweep.LaceMesh

/-! # The weighted macroscopic moment at a single marking scale -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Wind.Resolvent
set_option synthInstance.maxSize 512

namespace Window

variable {h V X x y : ℝ} {i j k a b c : ℤ}

variable {H L Q m F d : ℕ} {α ι : Type} [Fintype α] [Fintype ι] [DecidableEq ι]
  {u : Cutoffs} {s : α → Site L} {q₃ : Axis → α → ℝ} {η Φ Y : ℝ}

open Sweep.Chain TestSet Spray Mott.Wind.Scale


namespace Range
variable (g : Range L H Q m)
include g



variable {z : ℝ}

theorem sample_cut (hz : 0 ≤ z) {X : ℝ} (hx : 0 ≤ X) :
    let n := ⌈z / coarse L H⌉₊
    z ≤ coarse L H * n ∧ n * ((L:ℝ)^3)⁻¹ * X ≤ (z+1)*(X/H) := by
  intro n
  have he := g.pins_pos
  have hi : z / coarse L H ≤ n := Nat.le_ceil _
  refine ⟨(div_le_iff₀' he).mp hi,?_⟩
  have ha : (n:ℝ) < z / coarse L H + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hb : (n:ℝ) * coarse L H ≤ z + 1 := by
    have h := mul_le_mul_of_nonneg_right ha.le he.le
    rw [add_mul,div_mul_cancel₀ _ he.ne',one_mul] at h
    linarith only [h,g.pins_small]
  rw [coarse,div_eq_mul_inv] at hb
  have hp := g.pos
  rw [← mul_div_assoc,le_div_iff₀ hp]
  exact (show n * ((L:ℝ)^3)⁻¹ * X * H = n*((H:ℝ)*((L:ℝ)^3)⁻¹)*X by ring).trans_le
    (mul_le_mul_of_nonneg_right hb hx)

variable [NeZero L]

theorem sample_tail (hq : Crowded s Q) (hz : 0 ≤ z)
    (ht : (L:ℝ)^216 * Real.exp (-z) ≤ 1) (hx : (L:ℝ)^3 ≤ X) :
    (Fintype.card α:ℝ)^5 * Real.exp (-coarse L H * ⌈z / coarse L H⌉₊) ≤ X/H := by
  have he := (g.sample_cut hz (le_refl (0:ℝ))).1
  have ha := g.rare hx (by decide : 4 ≤ 60) (Real.exp_pos _).le ht
  refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)).trans
    ((((g.count hq hx).power 5).mul ha).toBudget.within (by decide))
  rw [neg_mul]
  exact neg_le_neg he

theorem sample_moment (hz : 0 ≤ z) (he : (L:ℝ)^216 * Real.exp (-z) ≤ 1)
    (D : Switches ι α) (hb : D.Built) (hf : Embedded D s q₃) (hq : Crowded s Q)
    (ha : Adequate u L Q m F η) (ht : u.N ≤ u.n) (hp : F ≤ L^3) (hr : η ≤ coarse L H)
    (ho : Bound ((L:ℝ)^12) (((L:ℝ)^12)^18 * coverRisk D η s Q m F) 0)
    {l : α → ℝ} (hl : ∀ i, 0 ≤ l i) (hl' : ∀ i, l i ≤ ((L:ℝ)^3)⁻¹)
    (hm : flow l univ ≤ 1) (d : ℕ) (j : Axis) (c : Toss ι) :
    let T := flow (q₃ j) univ ^ 2
    let Z := baseMass s q₃ (D.run c)
    |Lace.moment D l (q₃ j) d - Lace.led D (g.sample α) l (q₃ j) d| ≤
      Lace.toll d z * remainder L Q m H u T (T^2) Z (Z^2) := by
  intro T Z
  have hh := g.gap ht hp hr
  have hu := compared_opening D ho
  have hx : (L:ℝ)^3 ≤ sharedCost L u.W (T^2) (Z^2) :=
    le_add_of_nonneg_right (div_nonneg (fourthCost_pos _ _ (sq_nonneg _) (sq_nonneg _))
      (by positivity))
  exact Lace.moment_bound D (g.sample α) (fun _ => rfl) g.pins_pos g.pins_small
    hl hm (by positivity) hl' (fun x => (hf.2 j c x).1) hz d
    (missed_plan D hb hf hq ha hh hu j c) (drift_plan D hb hf hq ha hh hu j c)
    (g.sample_compare D hb hf hq ha ho hr hl hl' hm d j c)
    (shared_probes D hb hf hq ha hu j c hr g.pins_pos g.pins_small)
    (g.sample_cut hz (g.volume.le.trans hx)).2 (g.sample_tail hq hz he hx)

end Range

end Window

end Mott.Wind.Resolvent
