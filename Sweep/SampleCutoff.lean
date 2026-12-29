module

public import Sweep.SamplePoint

/-! # Removing first the volume, then auxiliary cutoffs in the transposition estimate -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep

variable {L n : ℕ} {v g : ℝ}


open Mott.Profile Mott.Marks
variable {r b C d k : ℕ} {i j : Fin r} {τ : Equiv.Perm (Fin r)} {δ : ℝ}


def remaining (r d : ℕ) (x : ℝ) := 2*((d:ℝ)^2 * |x|) + 5*((r:ℝ)^2 * (1/d))

theorem remaining_continuous (r d : ℕ) : Continuous (remaining r d) := by
  unfold remaining
  fun_prop

theorem volume_charge (r d b C : ℕ) (δ : ℝ) {x : ℕ → ℝ} {a : ℝ}
    (hx : Tendsto x atTop (𝓝 a)) :
    Tendsto (fun L => exchangeCost L r d (contactCost b C δ δ (x L)))
      atTop (𝓝 (remaining r d (contactCost b C δ δ a))) := by
  have hu : Continuous (fun y => contactCost b C δ δ y) := by
    unfold contactCost invoice err
    fun_prop
  have hd : Tendsto (fun L : ℕ => (d:ℝ)/L) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hb := (hu.continuousAt.tendsto.comp hx).abs
  have hn := ((((hb.const_mul ((d:ℝ)^2)).const_mul 2).add (hd.const_mul 2)).add
    ((((small_volume_term 2).const_add ((1:ℝ)/d)).const_mul ((r:ℝ)^2)).const_mul 5))
  simpa only [Function.comp_apply,exchangeCost,remaining,mul_zero,add_zero] using! hn

theorem rank_charge (b : ℕ) :
    Tendsto (fun C : ℕ => contactCost b C 0 0 0) atTop (𝓝 0) := by
  let F (x : ℝ) := 
    (2*(x*33) + 2*Real.sqrt (72*(travelCost b * (2*(4*(3*(50*(2*x*33)+2*x*33)))))) +
      72*(travelCost b * (2*(4*(3*(50*(2*x*33)+2*x*33))))))
  have he (C : ℕ) : contactCost b C 0 0 0 = F (1/(C:ℝ)) := by
    have hu : invoice C 0 0 = 3*(50*(2*(1/(C:ℝ))*33)+2*(1/(C:ℝ))*33) := by
      unfold invoice leak; ring
    simp only [contactCost,F,hu,err]
    simp
  have hc : Continuous F := by unfold F; fun_prop
  have hv : Tendsto (fun n : ℕ => 1/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h₀ : F 0 = 0 := by simp [F]
  simp_rw [he]
  simpa only [Function.comp_apply,h₀] using! hc.continuousAt.tendsto.comp hv

theorem choose_charge (b r : ℕ) {ε : ℝ} (hε : 0 < ε)
    {u : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 0)) :
    ∃ d : ℕ, 0 < d ∧ ∃ C : ℕ, 0 < C ∧ ∃ δ : ℝ, 0 < δ ∧
      ∃ k : ℕ, remaining r d (contactCost b C δ δ (u k)) < ε := by
  have hd : Tendsto (fun d : ℕ => remaining r d 0) atTop (𝓝 0) := by
    have hx : Tendsto (fun d : ℕ => 1/(d:ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa only [remaining,abs_zero,mul_zero,zero_add] using!
      (hx.const_mul ((r:ℝ)^2)).const_mul 5
  obtain ⟨d,hd₀,hd₁⟩ := ((eventually_gt_atTop 0).and (hd.eventually (gt_mem_nhds hε))).exists
  have hc := (remaining_continuous r d).continuousAt.tendsto.comp (rank_charge b)
  obtain ⟨C,hC,hC'⟩ := ((eventually_gt_atTop 0).and (hc.eventually (gt_mem_nhds hd₁))).exists
  change remaining r d (contactCost b C 0 0 0) < ε at hC'
  have ht : Continuous (fun δ => remaining r d (contactCost b C δ δ 0)) := by
    unfold remaining contactCost invoice leak err; fun_prop
  have hv : ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ := self_mem_nhdsWithin
  obtain ⟨δ,hδ,hδ'⟩ := (hv.and (ht.continuousWithinAt.tendsto.eventually
    (gt_mem_nhds hC'))).exists
  have hq : Continuous (fun x => remaining r d (contactCost b C δ δ x)) := by
    unfold remaining contactCost invoice err; fun_prop
  exact ⟨d,hd₀,C,hC,δ,hδ,((hq.continuousAt.tendsto.comp hu).eventually (gt_mem_nhds hδ')).exists⟩

end Sweep
