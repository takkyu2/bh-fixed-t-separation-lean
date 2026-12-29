module

public import Sweep.Fuel
public import Sweep.ShortMesh
public import Sweep.Omission
public import Winding.Link

/-! # An exponential upper bound on the self term in the cold strong-coupling region -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott.Short
set_option synthInstance.maxSize 512


open Sweep.Cluster
variable {S : Type} [Fintype S] [DecidableEq S] {L K p n m : ℕ} {r h w β : ℝ}


open Wind
variable [NeZero K]

def collapse (L : ℕ) :=
  (((L^3:ℕ):ℝ) * (800 * Real.exp (-(L:ℝ)/20))) *
    (((L^3:ℕ):ℝ) * (Catalogue.comparison * Real.exp (1/2)))

theorem mesh_collapse (P : MeshLaw (L^3) ((n+1)*(m+1)) (cubicRates L r) h
    (w/((n+1:ℕ):ℝ))) (hp : L^3 ≤ K) (H : Thin L r w h)
    (hf : ∀ y, fee space (fun z => localRate (boosted r) w h z * Real.exp (cost z))
      ((particles L K n m).objects univ) y ≤ 1/2)
    (hq : ∀ q, sector K n m (cubicRates L r) h (w / ((n+1:ℕ):ℝ)) q ≤
      Catalogue.comparison * sector K n m (cubicRates L r) h (w / ((n+1:ℕ):ℝ)) 0)
    (hr : 0 ≤ r) (hw : 0 ≤ w) (i : Axis) :
    meshI L K hp n m 0 hr hw i ≤ collapse L := by
  have ht (x : Site L) : (P.histories K).eval (fun z => fuel z x) ≤
      Catalogue.comparison * Real.exp (1/2) := by
    apply history_marker P hp H (d := trafficCost) _ hq x
    simp_rw [boost_identity H.large]
    exact hf
  let b := ((L^3:ℕ):ℝ) * (800 * Real.exp (-(L:ℝ)/20))
  rw [meshI_shift hp n m 0 h,meshI,actual,Weighted.joint_eval]
  refine le_trans ((P.histories K).eval_mono (g := fun z => b * ∑ x, fuel z x) ?_) ?_
  · intro z hz
    have hn : canonW (L^3) (cubicRates L r) h (w/((n+1:ℕ):ℝ)) z ≠ 0 :=
      (mem_filter.mp hz).2
    obtain ⟨he,hz'⟩ := canon_of_ne hn
    rw [canonW,ite_eq_left he] at hn
    let D := hz'.chart hp he
    refine Weighted.eval_upper _ (by rw [Weighted.positive_total,spool_total]) ?_
    exact fun π hπ => wire_bound D H.large (film_routed (supported_traffic _) hn)
      (D.follows_of_ne (mem_filter.mp hπ).2) i
  rw [Weighted.eval_mul,Weighted.eval_sum _ _ (fun x z => fuel z x),collapse]
  apply mul_le_mul_of_nonneg_left _ (by unfold b; positivity)
  refine (sum_le_sum (s := univ) fun x _ => ht x).trans_eq ?_
  rw [sum_const,card_univ,site_card,nsmul_eq_mul]

theorem boost_le : Real.exp (1/10)^2 ≤ 5/4 := by
  rw [sq,← Real.exp_add]
  have he := Real.add_one_le_exp (-(1/10+1/10))
  rw [Real.exp_neg,inv_eq_one_div] at he
  linarith [(le_div_iff₀ (Real.exp_pos _)).mp he]

theorem collapse_for_small :
    ∃ δ β₀ : ℝ, 0 < δ ∧ 512 ≤ β₀ ∧
      ∀ r, 0 ≤ r → r ≤ δ → ∀ β ≥ β₀, β*r^2 ≤ 1/480 →
      ∀ L : ℕ, 3 ≤ L → ∀ i, I L r β i ≤ collapse L := by
  obtain ⟨δ,hδ,hδ',d,hfee⟩ := uniform_fee
  have hd : (1:ℝ) ≤ ((d+1:ℕ):ℝ) := by exact_mod_cast Nat.succ_pos d
  refine ⟨δ/Real.exp (1/10),((d+1:ℕ):ℝ)*1024,by positivity,by linarith,?_⟩
  intro r hr hs β hb ht L hL i
  have hu : boosted r ≤ δ := (mul_comm _ _).le.trans ((le_div_iff₀ (Real.exp_pos _)).mp hs)
  have hrb : r ≤ boosted r := le_mul_of_one_le_left hr (Real.one_le_exp_iff.mpr (by norm_num))
  have hbt : β * (boosted r)^2 ≤ 1/384 := by
    unfold boosted
    rw [mul_pow,mul_left_comm]
    have hb' : 0 ≤ β := by linarith
    exact (mul_le_mul boost_le ht (by positivity) (by norm_num)).trans (by norm_num)
  obtain ⟨m,w,hw,huw,he⟩ := choose_layers (by norm_num : (0:ℝ) < 512) (by linarith : 512 ≤ β)
  have hm : d ≤ m := by
    have h : ((d+1:ℕ):ℝ) ≤ ((m+1:ℕ):ℝ) := by
      linarith [mul_le_mul_of_nonneg_left huw (Nat.cast_nonneg (α := ℝ) (m+1))]
    exact Nat.le_of_succ_le_succ (by exact_mod_cast h)
  rw [he] at hbt ⊢
  have hk : 2 ≤ L^3 := by have := Nat.pow_le_pow_left hL 3; omega
  let : NeZero (L^3) := ⟨by omega⟩
  have hu' : w ≤ 1024 := by linarith
  have hr' := hrb.trans (hu.trans hδ')
  refine le_of_tendsto (meshI_limit hL le_rfl m 0 hr (by linarith : 0 ≤ w) i) ?_
  filter_upwards [eventually_ge_atTop m,eventually_ge_atTop 2048] with n hn hn'
  obtain ⟨h,hh,hq,_⟩ := (cubic_dilute (m := m) (n := n) hL hr
    (hr'.trans (Wind.strength_le hu')) hw).uniform_sectors hk (supported_traffic _)
      (Wind.root_one hL) (rootVol_sq L)
  have H : Thin L r w h := ⟨hL,hr,hr',hw,hu',hh.trans (by norm_num)⟩
  have H' : Thin L (boosted r) w h := ⟨hL,hr.trans hrb,hu.trans hδ',hw,hu',H.center⟩
  exact mesh_collapse (thin_mesh hL hr hr' hw hh n m) le_rfl H
    (hfee _ H'.positive hu m hm w hw hu' hbt n hn (by omega) L _ hk h H' hh)
      hq hr (by linarith) i

end Mott.Short
