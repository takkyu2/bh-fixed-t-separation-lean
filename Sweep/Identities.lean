module

public import Sweep.Field
public import Sweep.Extension
public import Sweep.Charge

/-! # Physical character and individual integer windings including g = 0 -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep

variable {L n : ℕ} {v g : ℝ}


open scoped Matrix.Norms.Operator

theorem twist_scale (L : ℕ) (v : ℝ) (hg : 0 < g) (i : Axis) (φ : ℝ) :
    twistZ L v g i φ = Mott.twistedZ L g⁻¹ (v*g) i φ := by
  have he : twisted L g i φ = g • Mott.twistedNamed L g⁻¹ i φ := by
    have h (M : Matrix (Config L) (Config L) ℂ) :
        (↑(g⁻¹):ℂ) • M = g⁻¹ • M := by
      ext x y
      simp only [Matrix.smul_apply,smul_eq_mul]
      rfl
    rw [Mott.twistedNamed,h,smul_sub,smul_smul,mul_inv_cancel₀ hg.ne',one_smul]
    rfl
  rw [twistZ, he, smul_smul, neg_mul, ← Mott.twisted_named_trace]

theorem oneBody_eq (v : ℝ) (hg : 0 < g) (x y : Site L) :
    oneBody v g x y = Mott.G g⁻¹ (v*g) x y := by
  rw [oneBody, scaled_H L v hg, Z_eq L v hg, ← Mott.onebody_trace]
  rfl

theorem charge_response (hv : 512 ≤ v) (hg : G ≤ g) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ L : ℕ, 3 ≤ L →
      (∀ x y : Site L, |oneBody v g x y| ≤ C * Real.exp (-c * (separation x y:ℝ))) ∧
      ∀ i, 0 ≤ Y v g i L ∧ Y v g i L ≤ C * Real.exp (-c * L) := by
  obtain ⟨A,c,hA,hc,h⟩ := charge_at hv hg
  have hp := G_pos.trans_le hg
  refine ⟨g*A,c,mul_pos hp hA,hc,fun L hl => ⟨fun x y => ?_,fun i => ?_⟩⟩
  · rw [oneBody_eq v hp]
    exact ((h L hl).2.1 x y).trans (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left hA.le (G_one.trans hg)) (Real.exp_pos _).le)
  obtain ⟨h₁,h₂,_⟩ := (h L hl).2.2 i
  rw [Y_eq v hp,mul_assoc]
  exact ⟨mul_nonneg hp.le h₁,mul_le_mul_of_nonneg_left h₂ hp.le⟩

theorem twist_continuous (L : ℕ) (v : ℝ) (i : Axis) (φ : ℝ) :
    Continuous fun g => twistZ L v g i φ := by
  have ha : Continuous fun g => -v • twisted L g i φ := by
    unfold twisted
    fun_prop
  unfold twistZ
  apply Continuous.div_const
  exact continuous_finsetSum _ fun σ _ => continuous_finsetSum _ fun x _ =>
    (exp_continuous.comp ha).matrix_elem x (x ∘ σ)

theorem cos_characteristic (hl : 0 < L) (hv : 0 ≤ v) (hg : 0 ≤ g) (i : Axis) (φ : ℝ) :
    HasSum (fun n => ∑ h : History L n, mass v g h * Real.cos (φ * W h.2.2 i))
      ((twistZ L v g i φ).re / Z L v g) := by
  let f : ∀ n, History L n → ℝ := fun _ h => Real.cos (φ * W h.2.2 i)
  have hf (n) (h : History L n) : |f n h| ≤ 4^n :=
    (Real.abs_cos_le_one _).trans (one_le_pow₀ (by norm_num))
  have hc : ContinuousAt (fun x => (twistZ L v x i φ).re / Z L v x) g :=
    (Complex.continuous_re.comp (twist_continuous L v i φ)).continuousAt.div
      (continuous_Z L v).continuousAt (Z_pos L hv hg).ne'
  refine extend hv hg f hf hc fun a ha => ?_
  rw [twist_scale L v ha,Z_eq L v ha]
  change HasSum (fun n => ∑ h : History L n, mass v a h * f n h) _
  simp_rw [mass_eq v ha]
  exact Mott.cos_characteristic hl _ _ i φ

theorem lifted (hv : 0 ≤ v) (hg : 0 ≤ g) (h : History L n) (hh : mass v g h ≠ 0)
    (i : Axis) (A : Finset (Label L)) (ha : A ∈ cycles h.1) :
    displacement h.2.2 i A = L * WC h.2.2 i A := by
  have hn : 0 < raw v g h := by
    rw [mass_raw] at hh
    exact lt_of_le_of_ne (raw_compare hv hg le_rfl h).1 (right_ne_zero_of_mul hh).symm
  have hp : 0 < g + 1 := by positivity
  have he : 0 < mass v (g+1) h := by
    rw [mass_raw]
    exact mul_pos (factor_pos L hv hp.le)
      (hn.trans_le (raw_compare hv hg (by linarith : g ≤ g+1) h).2)
  rw [mass_eq v hp] at he
  refine Eq.trans ?_ (Mott.Wind.cycle_lift h he.ne' i A ha)
  refine sum_congr rfl fun j _ => sum_congr rfl fun a _ => ?_
  cases h.2.2 a <;> rfl

theorem turns (σ : Perm L) (w : Word L n) (i : Axis) :
    ∑ A ∈ cycles σ, WC w i A = W w i := Mott.Wind.turn_sum σ w i

theorem abs_wind (w : Word L n) (i : Axis) : |(W w i:ℝ)| ≤ n := by
  rw [W, Int.cast_sum]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans (sum_le_sum (g := fun _ => (1:ℝ)) (fun j _ => ?_)) (by simp)
  cases h : w j with
  | none => simp [crossing]
  | some p =>
    simp only [crossing,Option.elim_some,signStep]
    split_ifs <;> norm_num

theorem all_split (hv : 0 ≤ v) (hg : 0 ≤ g) (i : Axis) (L : ℕ) :
    I v g i L + J v g i L = total v g i L := by
  have hs := block_summable hv hg (L := L) (fun _ h => Mott.Wind.selfTerm i h)
    (fun _ h => (Mott.Wind.pointwise i h).1)
  have hc := block_summable hv hg (L := L) (fun _ h => Mott.Wind.crossTerm i h)
    (fun _ h => (Mott.Wind.cross_bound i h).trans (Mott.Wind.pointwise i h).2)
  refine (Summable.tsum_add hs hc).symm.trans ?_
  refine tsum_congr fun n => ?_
  rw [block,block,← sum_add_distrib]
  exact sum_congr rfl fun h _ => by rw [← mul_add,Mott.Wind.square_split]; rfl

end Sweep
