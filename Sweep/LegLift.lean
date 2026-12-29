module

public import Sweep.WindingTag

/-! # Resolving a bounded signed hop displacement from the two physical endpoints -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep

variable {L n : ℕ} {v g : ℝ}

namespace Kernel

variable {b c C : ℝ} {i k : Label L} {σ τ : Perm L}

variable {R : ℝ} {h : History L n}

def leg (w : Word L n) (d : Axis) (j : Label L) := (Mott.Wind.signedHops w d j : ℝ)

theorem leg_total (w : Word L n) (d : Axis) (A : Finset (Label L)) :
    ∑ j ∈ A, leg w d j = (displacement w d A : ℝ) := by
  rw [displacement,Int.cast_sum]
  refine sum_congr rfl fun j _ => congrArg Int.cast (sum_congr rfl fun a _ => ?_)
  cases w a <;> rfl

theorem leg_le (w : Word L n) (d : Axis) (j : Label L) :
    |leg w d j| ≤ activity {j} w := by
  have he := leg_total w d {j}
  rw [sum_singleton] at he
  rw [he,displacement,sum_singleton,Int.cast_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ => ?_)
  cases w a with
  | none => simp [visit]
  | some p =>
    by_cases hp : j = p.2 <;> simp [hp,visit,signStep,eq_comm (a := p.2)]
    split_ifs <;> norm_num

def fits (R : ℝ) (d : Axis) (x y : Site L) (z : ℝ) :=
  |z| ≤ R ∧ ∃ a : ℤ, z = ((y d).val : ℝ) - (x d).val + L * (a : ℝ)

def localStep (R : ℝ) (d : Axis) (x y : Site L) : ℝ :=
  if he : ∃ z, fits R d x y z then he.choose else 0

theorem local_le (hR : 0 ≤ R) (d : Axis) (x y : Site L) : |localStep R d x y| ≤ R := by
  unfold localStep
  split
  · rename_i he; exact he.choose_spec.1
  simpa using hR

theorem resolve {d : Axis} {x y : Site L} {z : ℝ} (hL : 2 * R < L)
    (hz : fits R d x y z) : localStep R d x y = z := by
  have he : ∃ z, fits R d x y z := ⟨z,hz⟩
  rw [localStep,dite_eq_left he]
  obtain ⟨hu,a,ha⟩ := he.choose_spec
  obtain ⟨hv,b,hb⟩ := hz
  by_cases hh : a = b
  · rw [ha,hb,hh]
  have ht := one_turn (sub_ne_zero.mpr hh)
  have hg : (L : ℝ) ≤ |he.choose-z| := by
    rw [ha,hb,show ∀ a b c : ℝ, c + L*a - (c + L*b) = L*(a-b) from by intros; ring,
      abs_mul,Nat.abs_cast,← Int.cast_sub]
    exact le_mul_of_one_le_right (by positivity) ht
  exact False.elim ((not_le.mpr hL) (by linarith [hg.trans (abs_sub _ _)]))

theorem leg_resolve (hv : 0 ≤ v) (hg : 0 ≤ g) (hh : mass v g h ≠ 0)
    (d : Axis) (j : Label L) (hL : 2 * R < L) (ha : activity {j} h.2.2 ≤ R) :
    localStep R d (h.2.1 j) (h.2.1 (h.1 j)) = leg h.2.2 d j := by
  have hn : 0 < raw v g h := by
    rw [mass_raw] at hh
    exact lt_of_le_of_ne (raw_compare hv hg le_rfl h).1 (right_ne_zero_of_mul hh).symm
  have hp : 0 < g + 1 := by positivity
  have he : 0 < mass v (g+1) h := by
    rw [mass_raw]
    exact mul_pos (factor_pos L hv hp.le)
      (hn.trans_le (raw_compare hv hg (by linarith : g ≤ g+1) h).2)
  rw [mass_eq v hp] at he
  have hw : Mott.weight (g+1)⁻¹ (v*(g+1)) h.2.1 h.2.2 ≠ 0 := by
    intro hw
    simp [Mott.mass,Mott.raw,hw] at he
  have hc : Mott.finish h.2.1 h.2.2 = h.2.1 ∘ h.1 := by
    by_contra hc
    simp [Mott.mass,Mott.raw,hc] at he
  refine resolve hL ⟨(leg_le _ _ _).trans ha,Mott.Wind.seamHops h.2.2 d j,?_⟩
  rw [leg,← Mott.Wind.particle_lift _ _ hw d j,hc]
  push_cast
  rfl

end Kernel
end Sweep
