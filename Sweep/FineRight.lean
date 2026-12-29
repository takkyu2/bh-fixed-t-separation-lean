module

public import Sweep.ShortMesh
public import Sweep.Omission

/-! # Right cutoff from a two-hop sum and a uniform error estimate -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott.Short
set_option synthInstance.maxSize 512


open Sweep.Cluster
variable {S : Type} [Fintype S] [DecidableEq S] {L K p n m : ℕ} {r h w β : ℝ}


theorem precision_tail :
    ∃ δ β₀ : ℝ, 0 < δ ∧ 512 ≤ β₀ ∧
      ∀ r, 0 ≤ r → r ≤ δ → ∀ β ≥ β₀, β*r^2 ≤ 1/384 →
      ∀ L : ℕ, 3 ≤ L → ∀ k, Marked.tail L r β k ≤ limitBound k := by
  obtain ⟨δ,hδ,hδ',d,hfee⟩ := uniform_fee
  have hd : (1:ℝ) ≤ ((d+1:ℕ):ℝ) := by exact_mod_cast Nat.succ_pos d
  refine ⟨δ,((d+1:ℕ):ℝ)*1024,hδ,by linarith,?_⟩
  intro r hr hs β hb ht L hL k
  obtain ⟨m,w,hw,hu,he⟩ := choose_layers (by norm_num : (0:ℝ) < 512) (by linarith : 512 ≤ β)
  have hm : d ≤ m := by
    have h : ((d+1:ℕ):ℝ) ≤ ((m+1:ℕ):ℝ) := by
      linarith [mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α := ℝ) (m+1))]
    exact Nat.le_of_succ_le_succ (by exact_mod_cast h)
  rw [he] at ht ⊢
  have hk : 2 ≤ L^3 := by have := Nat.pow_le_pow_left hL 3; omega
  let : NeZero (L^3) := ⟨by omega⟩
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
  exact mesh_bound (thin_mesh hL hr hr' hw hh n m) le_rfl H
    (hfee r hr hs m hm w hw hu' ht n hn (by omega) L _ hk h H hh) hq k

end Mott.Short
