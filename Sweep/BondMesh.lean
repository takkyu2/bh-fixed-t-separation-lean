module

public import Sweep.BondTail
public import Sweep.ShortMesh

/-! # Exponential cycle tails up to and including exchange time log(9/7) -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott.Short
set_option synthInstance.maxSize 512


open Sweep.Cluster
variable {S : Type} [Fintype S] [DecidableEq S] {L K p n m : ℕ} {r h w β : ℝ}


open Sweep
open scoped Fin.CommRing

variable [NeZero K] [NeZero L] {d R : ℕ} {τ : Type} [Fintype τ] [DecidableEq τ]
  (cal : Calendar τ m d) (hk : 2 ≤ K) (P : MeshLaw (L^3) ((n+1)*(m+1))
    (cubicRates L r) h (w/((n+1:ℕ):ℝ)))

def cycleBound (R k : ℕ) :=
  Book.tailFactor R k * (Catalogue.comparison * Real.exp (1/2))

include hk P in
theorem bond_mesh (hp : L^3 ≤ K) (hl : 19 ≤ L) (H : Thin L r w h) (hh : |h| ≤ 1/8)
    (hn : 2048 ≤ n+1) (hd : 1 ≤ d) (hd' : d ≤ m+1)
    (ht : 2 * (((m+1:ℕ):ℝ) * w * r^2) ≤ Real.log (9/7))
    (hR : Geo.initialCost * Geo.ratio^(R+1) ≤ 1/8)
    (he : Thin.omitted m n d cal.layersᶜ.card r w ≤ Geo.toll R)
    (hq : ∀ q, sector K n m (cubicRates L r) h (w / ((n+1:ℕ):ℝ)) q ≤
      Catalogue.comparison * sector K n m (cubicRates L r) h (w / ((n+1:ℕ):ℝ)) 0)
    (k : ℕ) :
    Marked.traceMass (cubicMesh L (m+1) (n+1) r 0 w) k /
      symTrace (cubicMesh L (m+1) (n+1) r 0 w) ≤ cycleBound R k := by
  let f := fun x (z : Film (Site L) K n m) =>
    Neutral.weigh (Geo.hood L) space (fun y => Geo.toll R*(excess y:ℝ)) x R
      (pool cal hk n L) (pieces (cubicGraph L) z)
  rw [← Marked.adjust L m n r h w,mesh_ratio P,P.law_eval hp]
  refine le_trans ((P.histories K).eval_mono (g := fun z =>
    Book.tailFactor R k * ((∑ x, f x z) / (L^3:ℕ))) ?_) ?_
  · intro z hz
    have hw : canonW (L^3) (cubicRates L r) h (w/((n+1:ℕ):ℝ)) z ≠ 0 :=
      (mem_filter.mp hz).2
    exact (registerFilm cal hk H.large hp hw).tail_spool R k
  rw [Weighted.eval_mul,cycleBound,Weighted.eval_div,Weighted.eval_sum _ _ f]
  apply mul_le_mul_of_nonneg_left _ (Book.tailFactor_pos R k).le
  have hL : 0 < L := by omega
  rw [div_le_iff₀ (by positivity : (0:ℝ) < (L^3:ℕ))]
  refine le_trans (sum_le_sum fun x _ => bond_history cal hk P hp hl H hh hn hd hd' ht hR he hq
    (Geo.toll_pos R).le ((Geo.toll_le R).trans (Geo.drift_le R)) x) ?_
  rw [sum_const,card_univ,site_card,nsmul_eq_mul,mul_comm]

omit [NeZero K] [NeZero L] [Fintype τ] [DecidableEq τ] in
theorem sharp_tail (hR : Geo.initialCost * Geo.ratio^(R+1) ≤ 1/8) :
    ∃ δ β₀ : ℝ, 0 < δ ∧ 512 ≤ β₀ ∧
      ∀ r, 0 ≤ r → r ≤ δ → ∀ β ≥ β₀, 2*(β*r^2) ≤ Real.log (9/7) →
      ∀ L : ℕ, 19 ≤ L → ∀ k, Marked.tail L r β k ≤ cycleBound R k := by
  obtain ⟨d,hd,δ,hδ,hδ',hfee⟩ := uniform_error (Geo.toll_pos R)
  have hd' : (1:ℝ) ≤ ((d+1:ℕ):ℝ) := by exact_mod_cast Nat.succ_pos d
  refine ⟨δ,((d+1:ℕ):ℝ)*1024,hδ,by linarith,?_⟩
  intro r hr hs β hb ht L hl k
  have hL : 3 ≤ L := by omega
  let : NeZero L := ⟨by omega⟩
  obtain ⟨m,w,hw,hu,he⟩ := choose_layers (by norm_num : (0:ℝ) < 512) (by linarith : 512 ≤ β)
  have hm : d ≤ m := by
    have h : ((d+1:ℕ):ℝ) ≤ ((m+1:ℕ):ℝ) := by
      linarith [mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α := ℝ) (m+1))]
    exact Nat.le_of_succ_le_succ (by exact_mod_cast h)
  obtain ⟨J,cal,hcal⟩ := calendar_exists hm
  rw [he] at ht ⊢
  have hk : 2 ≤ L^3 := by have := Nat.pow_le_pow_left hL 3; omega
  have hu' : w ≤ 1024 := by linarith
  have hr' := hs.trans hδ'
  refine le_of_tendsto_of_tendsto
    ((Marked.mesh_tail (by omega : 0 < L) (m+1) k r 0 w hr (by linarith)).comp
      (tendsto_add_atTop_nat 1)) tendsto_const_nhds ?_
  filter_upwards [eventually_ge_atTop m,eventually_ge_atTop 2048] with n hn hn'
  obtain ⟨h,hh,hq,_⟩ := (cubic_dilute (m := m) (n := n) hL hr
    (hr'.trans (Wind.strength_le hu')) hw).uniform_sectors hk (supported_traffic _)
      (Wind.root_one hL) (rootVol_sq L)
  have H : Thin L r w h := ⟨hL,hr,hr',hw,hu',hh.trans (by norm_num)⟩
  exact bond_mesh cal hk (thin_mesh hL hr hr' hw hh n m) le_rfl hl H hh (by omega) hd
    (by omega) ht hR (by rw [hcal]; exact hfee r hr hs m hm w hw hu' ht n hn) hq k

end Mott.Short
