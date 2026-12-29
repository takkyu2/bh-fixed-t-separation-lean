module

public import Sweep.BondWire
public import Sweep.BondMesh

/-! # Subcritical individual winding at exchange times at most log(9/7) -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott.Short
set_option synthInstance.maxSize 512


open Sweep.Cluster
variable {S : Type} [Fintype S] [DecidableEq S] {L K p n m : ℕ} {r h w β : ℝ}


open Wind
open Sweep.Cluster
variable {S : Type} [Fintype S] [DecidableEq S] {L K p n m : ℕ} {r h w β : ℝ}


open Sweep
open scoped Fin.CommRing

variable [NeZero K] [NeZero L] {d R : ℕ} {τ : Type} [Fintype τ] [DecidableEq τ]
  (cal : Calendar τ m d) (hk : 2 ≤ K) (P : MeshLaw (L^3) ((n+1)*(m+1))
    (cubicRates L r) h (w/((n+1:ℕ):ℝ)))


def shutdown (R L m : ℕ) :=
  ((L^3:ℕ):ℝ) * Book.fall R L * (240000 * (volume L m)^5 * Catalogue.comparison +
    ((L^3:ℕ):ℝ) * (Catalogue.comparison * Real.exp (1/2)))

include hk P in
theorem wire_mesh (hp : L^3 ≤ K) (hl : 19 ≤ L) (H : Thin L r w h) (hh : |h| ≤ 1/8)
    (hn : 2048 ≤ n+1) (hd : 1 ≤ d) (hd' : d ≤ m+1)
    (ht : 2 * (((m+1:ℕ):ℝ) * w * r^2) ≤ Real.log (9/7))
    (hR : Geo.initialCost * Geo.ratio^(R+1) ≤ 1/8)
    (he : Thin.omitted m n d cal.layersᶜ.card r w ≤ Geo.toll R)
    (hq : ∀ q, sector K n m (cubicRates L r) h (w / ((n+1:ℕ):ℝ)) q ≤
      Catalogue.comparison * sector K n m (cubicRates L r) h (w / ((n+1:ℕ):ℝ)) 0)
    (hb : boosted r ≤ strength) (hr : 0 ≤ r) (hw : 0 ≤ w) (i : Axis) :
    meshI L K hp n m 0 hr hw i ≤ shutdown R L m := by
  let f := fun x (z : Film (Site L) K n m) =>
    Neutral.weigh (Geo.hood L) space (fun y => 0*(excess y:ℝ)) x R
      (pool cal hk n L) (pieces (cubicGraph L) z)
  rw [meshI_shift hp n m 0 h,meshI,actual,Weighted.joint_eval]
  refine le_trans ((P.histories K).eval_mono (g := fun z =>
    ((L^3:ℕ):ℝ) * Book.fall R L * (powerCost z + ∑ x, f x z)) ?_) ?_
  · intro z hz
    have hn' : canonW (L^3) (cubicRates L r) h (w/((n+1:ℕ):ℝ)) z ≠ 0 :=
      (mem_filter.mp hz).2
    exact (registerFilm cal hk H.large hp hn').spool_cost R i
  rw [Weighted.eval_mul,shutdown,Weighted.eval_add,Weighted.eval_sum _ _ f]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (Nat.cast_nonneg _) (Book.fall_pos _ _).le)
  apply add_le_add (powerCost_mean P hp H hb hq)
  refine le_trans (sum_le_sum fun x _ => bond_history cal hk P hp hl H hh hn hd hd' ht hR he hq
    le_rfl (by norm_num) x) ?_
  rw [sum_const,card_univ,site_card,nsmul_eq_mul]

omit [NeZero K] [NeZero L] [Fintype τ] [DecidableEq τ] in
theorem sharp_shutdown (hR : Geo.initialCost * Geo.ratio^(R+1) ≤ 1/8) :
    ∃ δ β₀ : ℝ, 0 < δ ∧ 512 ≤ β₀ ∧
      ∀ r, 0 ≤ r → r ≤ δ → ∀ β ≥ β₀, 2*(β*r^2) ≤ Real.log (9/7) →
      ∃ m : ℕ, ∀ L : ℕ, 19 ≤ L → ∀ i, I L r β i ≤ shutdown R L m := by
  obtain ⟨d,hd,δ,hδ,hδ',hfee⟩ := uniform_error (Geo.toll_pos R)
  have hd' : (1:ℝ) ≤ ((d+1:ℕ):ℝ) := by exact_mod_cast Nat.succ_pos d
  refine ⟨δ/Real.exp (1/10),((d+1:ℕ):ℝ)*1024,by positivity,by linarith,?_⟩
  intro r hr hs β hb ht
  have hu₁ : boosted r ≤ δ := (mul_comm _ _).le.trans ((le_div_iff₀ (Real.exp_pos _)).mp hs)
  have hs' : r ≤ δ := (le_mul_of_one_le_left hr (Real.one_le_exp_iff.mpr
    (by norm_num : (0:ℝ) ≤ 1/10))).trans hu₁
  obtain ⟨m,w,hw,hu,he⟩ := choose_layers (by norm_num : (0:ℝ) < 512) (by linarith : 512 ≤ β)
  have hm : d ≤ m := by
    have h : ((d+1:ℕ):ℝ) ≤ ((m+1:ℕ):ℝ) := by
      linarith [mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α := ℝ) (m+1))]
    exact Nat.le_of_succ_le_succ (by exact_mod_cast h)
  obtain ⟨J,cal,hcal⟩ := calendar_exists hm
  refine ⟨m,?_⟩
  intro L hl i
  have hL : 3 ≤ L := by omega
  let : NeZero L := ⟨by omega⟩
  rw [he] at ht ⊢
  have hk : 2 ≤ L^3 := by have := Nat.pow_le_pow_left hL 3; omega
  have hu' : w ≤ 1024 := by linarith
  have hr' := hs'.trans hδ'
  refine le_of_tendsto (meshI_limit hL le_rfl m 0 hr (by linarith : 0 ≤ w) i) ?_
  filter_upwards [eventually_ge_atTop m,eventually_ge_atTop 2048] with n hn hn'
  obtain ⟨h,hh,hq,_⟩ := (cubic_dilute (m := m) (n := n) hL hr
    (hr'.trans (Wind.strength_le hu')) hw).uniform_sectors hk (supported_traffic _)
      (Wind.root_one hL) (rootVol_sq L)
  have H : Thin L r w h := ⟨hL,hr,hr',hw,hu',hh.trans (by norm_num)⟩
  exact wire_mesh cal hk (thin_mesh hL hr hr' hw hh n m) le_rfl hl H hh (by omega) hd
    (by omega) ht hR (by rw [hcal]; exact hfee r hr hs' m hm w hw hu' ht n hn) hq (hu₁.trans hδ') hr
      (by linarith) i

end Mott.Short
