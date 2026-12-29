module

public import Sweep.TailBound
public import Mott.ChargeDecay

/-! # Exponential cycle tails at small exchange time with no local occupancy restriction -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott.Short
set_option synthInstance.maxSize 512


open Sweep.Cluster
variable {S : Type} [Fintype S] [DecidableEq S] {L K p n m : ℕ} {r h w β : ℝ}


variable [NeZero K]

def limitBound (k : ℕ) := prefactor k * (Catalogue.comparison * Real.exp (1/2))

theorem mesh_bound (P : MeshLaw (L^3) ((n+1)*(m+1)) (cubicRates L r) h
    (w/((n+1:ℕ):ℝ))) (hp : L^3 ≤ K) (H : Thin L r w h) (hf : ∀ y, fee space (fun z => localRate r w h z * Real.exp (cost z))
      ((particles L K n m).objects univ) y ≤ 1/2)
    (hq : ∀ q, sector K n m (cubicRates L r) h (w / ((n+1:ℕ):ℝ)) q ≤
      Catalogue.comparison * sector K n m (cubicRates L r) h (w / ((n+1:ℕ):ℝ)) 0)
    (k : ℕ) :
    Marked.traceMass (cubicMesh L (m+1) (n+1) r 0 w) k /
      symTrace (cubicMesh L (m+1) (n+1) r 0 w) ≤ limitBound k := by
  rw [← Marked.adjust L m n r h w,mesh_ratio P,P.law_eval hp]
  refine le_trans ((P.histories K).eval_mono (g := fun z =>
      prefactor k * averageMark (L^3) (cubicGraph L) z) ?_) ?_
  · intro z hz
    have hne : canonW (L^3) (cubicRates L r) h (w/((n+1:ℕ):ℝ)) z ≠ 0 :=
      (mem_filter.mp hz).2
    obtain ⟨he,hz'⟩ := canon_of_ne hne
    rw [canonW,ite_eq_left he] at hne
    exact expand_bound hp (film_routed (supported_traffic _) hne) hz' he k
  rw [Weighted.eval_mul, limitBound]
  apply mul_le_mul_of_nonneg_left _ (prefactor_pos k).le
  unfold averageMark
  rw [Weighted.eval_div, Weighted.eval_sum _ _ (fun x z =>
    marker space cost x (pieces (cubicGraph L) z))]
  have hL : 0 < L := by linarith [H.large]
  rw [div_le_iff₀ (by positivity : (0:ℝ) < (L^3:ℕ))]
  refine le_trans (sum_le_sum fun x _ => history_marker P hp H hf hq x) ?_
  rw [sum_const,card_univ,site_card,nsmul_eq_mul,mul_comm]

theorem thin_mesh (hL : 3 ≤ L) (hr : 0 ≤ r) (hr' : r ≤ strength)
    (hw : 512 ≤ w) (hh : |h| ≤ 1/8) (n m : ℕ) :
    MeshLaw (L^3) ((n+1)*(m+1)) (cubicRates L r) h (w/((n+1:ℕ):ℝ)) := by
  refine ⟨(site_card L).symm,div_pos (by linarith) (by positivity),?_,hh.trans (by norm_num),
    cubic_positive hr,traffic_diag (by omega) _,fun x => ?_⟩
  · rw [Nat.cast_mul,← mul_assoc,div_mul_cancel₀ _ (by positivity)]
    exact le_trans (by linarith : (1:ℝ) ≤ w)
      (le_mul_of_one_le_right (by linarith) (by exact_mod_cast Nat.succ_pos m))
  have h₁ : r ≤ 1 := by
    have h₂ := Real.exp_le_one_iff.mpr (by norm_num : -((1024:ℝ)/8)-3 ≤ 0)
    exact hr'.trans (by unfold strength rateRadius; linarith only [h₂])
  exact (cubicRates_sum hr x).trans (mul_le_of_le_one_right (by norm_num) h₁)

theorem short_layers (hL : 3 ≤ L) (hr : 0 ≤ r) (hr' : r ≤ strength)
    (hw : 512 ≤ w) (hu : w ≤ 1024) (ht : ((m+1:ℕ):ℝ)*w*r^2 ≤ 512*strength^2)
    (k : ℕ) : Marked.tail L r (((m+1:ℕ):ℝ)*w) k ≤ limitBound k := by
  have hk : 2 ≤ L^3 := by have := Nat.pow_le_pow_left hL 3; omega
  let : NeZero (L^3) := ⟨by omega⟩
  refine le_of_tendsto_of_tendsto
    ((Marked.mesh_tail (by omega : 0 < L) (m+1) k r 0 w hr (by linarith)).comp
      (tendsto_add_atTop_nat 1)) tendsto_const_nhds (Eventually.of_forall fun n => ?_)
  obtain ⟨h,hh,hq,_⟩ := (cubic_dilute (m := m) (n := n) hL hr
    (hr'.trans (Wind.strength_le hu)) hw).uniform_sectors hk (supported_traffic _)
      (Wind.root_one hL) (rootVol_sq L)
  exact mesh_bound (thin_mesh hL hr hr' hw hh n m) le_rfl
    ⟨hL,hr,hr',hw,hu,hh.trans (by norm_num)⟩
    (fun y => (space_fee ⟨hL,hr,hr',hw,hu,hh.trans (by norm_num)⟩ hh y).trans
      (intensity_small hw ht)) hq k

theorem tail_bound (hL : 3 ≤ L) (hr : 0 ≤ r) (hr' : r ≤ strength)
    (hb : 512 ≤ β) (ht : β*r^2 ≤ 512*strength^2) (k : ℕ) :
    Marked.tail L r β k ≤ limitBound k := by
  obtain ⟨m,w,hw,hu,he⟩ := choose_layers (by norm_num) hb
  rw [he] at ht ⊢
  exact short_layers hL hr hr' hw (by linarith) ht k

end Mott.Short
