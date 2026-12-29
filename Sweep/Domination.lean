module

public import Sweep.Law
public import Sweep.Borel
public import Winding.Identification

/-! # A common integrable majorant up to and including the ideal gas -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep

variable {L n : ℕ} {v g : ℝ}


variable {a b : ℝ}

def raw (v g : ℝ) (h : History L n) :=
  if (List.ofFn h.2.2).foldl advance h.2.1 = h.2.1 ∘ h.1 then
    (n.factorial:ℝ)⁻¹ * weight v g h.2.1 h.2.2 else 0

def factor (L : ℕ) (v g : ℝ) := Real.exp (-(shift L v g)) / ((L^3).factorial * Z L v g)

theorem mass_raw (v g : ℝ) (h : History L n) : mass v g h = factor L v g * raw v g h := by
  rw [mass,factor,raw,div_mul_eq_mul_div]

theorem factor_pos (L : ℕ) (hv : 0 ≤ v) (hg : 0 ≤ g) : 0 < factor L v g :=
  div_pos (Real.exp_pos _) (mul_pos (by positivity) (Z_pos L hv hg))

theorem raw_compare (hv : 0 ≤ v) (ha : 0 ≤ a) (hb : a ≤ b) (h : History L n) :
    0 ≤ raw v a h ∧ raw v a h ≤ raw v b h := by
  have step (x : Config L) (e : Event L) : 0 ≤ rate v a x e ∧ rate v a x e ≤ rate v b x e := by
    cases e with
    | some z => simp only [rate,Option.elim_some]; split <;> exact ⟨by positivity, le_rfl⟩
    | none =>
      have hk : pairs x ≤ ((L^3:ℕ):ℝ)^2 := Mott.potential_le (Mott.occupation x)
      simp only [rate,Option.elim_none,shift,← mul_sub]
      exact ⟨mul_nonneg (mul_nonneg hv ha) (sub_nonneg.mpr hk),
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb hv) (sub_nonneg.mpr hk)⟩
  have wt (x : Config L) (w : Word L n) :
      0 ≤ weight v a x w ∧ weight v a x w ≤ weight v b x w := by
    unfold weight
    generalize List.ofFn w = l
    induction l generalizing x with
    | nil => exact ⟨zero_le_one,le_rfl⟩
    | cons e w ih =>
      obtain ⟨hx,hy⟩ := step x e
      obtain ⟨hw,hw'⟩ := ih (advance x e)
      exact ⟨mul_nonneg hx hw,mul_le_mul hy hw' hw (hx.trans hy)⟩
  unfold raw
  split
  · exact ⟨mul_nonneg (by positivity) (wt _ _).1,
      mul_le_mul_of_nonneg_left (wt _ _).2 (by positivity)⟩
  exact ⟨le_rfl,le_rfl⟩

theorem mass_nonneg (hv : 0 ≤ v) (hg : 0 ≤ g) (h : History L n) : 0 ≤ mass v g h := by
  rw [mass_raw]
  exact mul_nonneg (factor_pos _ hv hg).le (raw_compare hv hg le_rfl h).1

theorem continuous_factor (L : ℕ) (hv : 0 ≤ v) (hg : 0 ≤ g) :
    ContinuousAt (factor L v) g := by
  apply ContinuousAt.div
  · unfold shift; fun_prop
  exacts [continuousAt_const.mul (continuous_Z L v).continuousAt,
    (mul_pos (by positivity) (Z_pos L hv hg)).ne']

theorem continuous_mass (hv : 0 ≤ v) (hg : 0 ≤ g) (h : History L n) :
    ContinuousAt (fun x => mass v x h) g := by
  simp_rw [mass_raw]
  apply (continuous_factor L hv hg).mul
  unfold raw
  split
  · exact continuousAt_const.mul (continuous_weight v _ _).continuousAt
  · exact continuousAt_const

def majorant (L : ℕ) (v g : ℝ) (n : ℕ) :=
  ∑ h : History L n, mass v g h * 4^n

theorem majorant_pos (L : ℕ) (v : ℝ) (hg : 0 < g) : Summable (majorant L v g) := by
  unfold majorant
  simp_rw [mass_eq v hg]
  exact Mott.majorant_summable L _ _

theorem control (L : ℕ) (hv : 0 ≤ v) (hg : 0 ≤ g) :
    ∃ u : ℕ → ℝ, Summable u ∧
      (∀ n, majorant L v g n ≤ u n) ∧
        ∀ᶠ a in 𝓝[>] g, ∀ n, majorant L v a n ≤ u n := by
  have hb : 0 < g+1 := by positivity
  let C := (factor L v g + 1) / factor L v (g+1)
  have h (a) (ha : 0 ≤ a) (ha' : a ≤ g+1) (hf : factor L v a ≤ factor L v g + 1) (n : ℕ) :
      majorant L v a n ≤ C * majorant L v (g+1) n := by
    rw [majorant,majorant,mul_sum]
    refine sum_le_sum fun h _ => ?_
    rw [← mul_assoc,mass_raw,mass_raw,← mul_assoc (C),show C * factor L v (g+1) =
        factor L v g + 1 from div_mul_cancel₀ _ (factor_pos L hv hb.le).ne']
    obtain ⟨h₁,h₂⟩ := raw_compare hv ha ha' h
    exact mul_le_mul_of_nonneg_right (mul_le_mul hf h₂ h₁ ((factor_pos _ hv ha).le.trans hf))
      (by positivity)
  refine ⟨_, (majorant_pos L v hb).mul_left C,h g hg (by linarith) (by linarith),?_⟩
  have he : ∀ᶠ a in 𝓝 g, factor L v a < factor L v g + 1 :=
    (continuous_factor L hv hg).eventually (gt_mem_nhds (by linarith))
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (show g < g+1 by linarith)),he.filter_mono nhdsWithin_le_nhds] with a h₁ h₂ h₃
  exact h a (hg.trans (le_of_lt h₁)) (le_of_lt h₂) h₃.le

theorem majorant_summable (L : ℕ) (hv : 0 ≤ v) (hg : 0 ≤ g) :
    Summable (majorant L v g) := by
  obtain ⟨u,hu,h,_⟩ := control L hv hg
  exact Summable.of_nonneg_of_le (fun n => sum_nonneg fun _ _ =>
    mul_nonneg (mass_nonneg hv hg _) (by positivity)) h hu

end Sweep
