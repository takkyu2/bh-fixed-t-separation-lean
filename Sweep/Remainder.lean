module

public import Sweep.LaunchPool
public import Sweep.HistoryMoment

/-! # The marked rate of discarded clock trajectories at one spatial site -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott.Short
set_option synthInstance.maxSize 512


open Sweep.Cluster
variable {S : Type} [Fintype S] [DecidableEq S] {L K p n m : ℕ} {r h w β : ℝ}


open Sweep
variable [NeZero K] {d : ℕ} {τ : Type} [Fintype τ] (cal : Calendar τ m d) (hk : 2 ≤ K)

theorem cost_identity (z : Film S K n m) : 2 * cost z = ∑ x ∈ space z, (initial z x:ℝ) := by
  have he : (excess z:ℝ) = ∑ x ∈ space z, ((initial z x:ℝ)-1) := by
    rw [excess_cast]
    symm
    refine sum_subset (subset_univ _) fun x _ hx => ?_
    rw [outside (fun ha => hx (mem_space.mpr ⟨0,ha⟩)),Nat.cast_one,sub_self]
  rw [cost,he,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one]
  ring

theorem charge_target (z : Film S K n m) {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1/2) :
    a*(excess z:ℝ) ≤ cost z := by
  rcases le_total (excess z:ℝ) 0 with h|h
  · refine (mul_nonpos_of_nonneg_of_nonpos ha h).trans ?_
    have he := cost_identity z
    have ht := sum_nonneg (s := space z) fun x _ => Nat.cast_nonneg (α := ℝ) (initial z x)
    linarith
  unfold cost
  linarith [mul_le_mul_of_nonneg_right ha' h,Nat.cast_nonneg (α := ℝ) (space z).card]

theorem omit_charge (H : Thin L r w h) (hh : |h| ≤ 1/8) (hd : d ≤ m+1)
    {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1/2) (x : Site L) :
    fee space (Geo.boost (localRate r w h) (fun z => a*(excess z:ℝ)))
      ((particles L K n m).objects univ \ pool cal hk n L) x ≤
      Thin.omitted m n d (cal.layersᶜ).card r w := by
  have H' : Thin L r w (raised m w h) :=
    { H with center := raised_bound m H.lower hh }
  have hh' := H'.strays_bound (n := n) hk {x} hd cal.zero_out
  rw [card_singleton,Nat.cast_one,one_mul] at hh'
  rw [fee,← sum_filter]
  refine le_trans ?_ hh'
  let T := ((particles L K n m).objects univ \ pool cal hk n L).filter (fun z => x ∈ space z)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (show T ⊆ strays hk n d cal.layers {x} from ?_) (fun z _ _ => H'.cost_nonneg z))
  · refine sum_le_sum fun z _ => le_trans ?_ (raised_charge H z)
    unfold Sweep.Cluster.charge Geo.boost
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (charge_target z ha ha')) (H.nonneg _)) (Real.exp_pos _).le
  intro z hz
  obtain ⟨ho,hx⟩ := mem_filter.mp hz
  obtain ⟨ho,hn⟩ := mem_sdiff.mp ho
  refine mem_filter.mpr ⟨ho,⟨x,mem_singleton_self _,mem_space.mp hx⟩,?_⟩
  intro he
  obtain ⟨j,hj,e,_,u,rfl⟩ := mem_launches.mp he
  exact hn (mem_launches.mpr ⟨j,hj,e,mem_univ _,u,rfl⟩)

end Mott.Short
