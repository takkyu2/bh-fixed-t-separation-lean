module

public import Mott.Calendar
public import Sweep.CanonicalBonds
public import Sweep.Omission
public import Sweep.Population

/-! # Exact clock pool and bond intensity for the subcritical side -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott.Short
set_option synthInstance.maxSize 512


open Sweep.Cluster
variable {S : Type} [Fintype S] [DecidableEq S] {L K p n m : ℕ} {r h w β : ℝ}


open Sweep
variable [NeZero K] {d : ℕ} {τ : Type} [Fintype τ] (cal : Calendar τ m d)
  (hk : 2 ≤ K) {z : Film (Site L) K n m}

def pool (cal : Calendar τ m d) (hk : 2 ≤ K) (n L : ℕ) := launches hk n d cal.layers (univ : Finset (Edge L))

def versions (Y : Finset (Site L)) : Finset (Edge L) :=
  univ.filter fun e => {src e,dst e} = Y

omit [NeZero K] [Fintype τ] in
theorem versions_card (hl : 3 ≤ L) (Y : Finset (Site L)) :
    (versions Y).card ≤ 2 := by
  by_cases hs : (versions Y).Nonempty
  · obtain ⟨e,he⟩ := hs
    have h : Y.card ≤ 2 := by rw [← (mem_filter.mp he).2]; exact card_le_two
    refine (card_le_card_of_injOn src ?_ ?_).trans h
    · intro i hi
      rw [mem_coe,← (mem_filter.mp hi).2]
      simp
    intro i hi j hj heq
    have hh : ({src i,dst i} : Finset (Site L)) = {src j,dst j} :=
      (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm
    rw [heq] at hh
    exact edge_unique hl heq (Geo.wire_cancel hh)
  rw [not_nonempty_iff_eq_empty.mp hs]; simp

theorem pool_blank (hl : 3 ≤ L) (hz : z ∈ pool cal hk n L) (x : Site L) :
    (0,x) ∉ support z := by
  obtain ⟨j,hj,e,_,u,rfl⟩ := mem_launches.mp hz
  rw [ring_support hk hl e (cal.safe hj)]
  intro h
  have he : j = 0 := le_antisymm (mem_Icc.mp (mem_product.mp h).1).1 (Fin.zero_le _)
  exact cal.zero_out (he ▸ hj)

theorem pool_neutral (hl : 3 ≤ L) (n : ℕ) :
    ∀ z ∈ pool cal hk n L, excess z = 0 := by
  intro z hz
  have ht : (excess z:ℝ) = 0 := by
    rw [excess_cast]
    exact sum_eq_zero fun x _ => by rw [outside (pool_blank cal hk hl hz x)]; norm_num
  exact_mod_cast ht

theorem by_bond (hl : 3 ≤ L) (n : ℕ) (Y : Finset (Site L)) :
    Bits.group space (pool cal hk n L) Y = launches hk n d cal.layers (versions Y) := by
  ext z
  rw [Bits.group,mem_filter,pool,mem_launches,mem_launches]
  constructor
  · rintro ⟨⟨j,hj,e,_,u,rfl⟩,he⟩
    rw [ring_columns hk hl e (cal.safe hj)] at he
    exact ⟨j,hj,e,mem_filter.mpr ⟨mem_univ _,he⟩,u,rfl⟩
  rintro ⟨j,hj,e,he,u,rfl⟩
  exact ⟨⟨j,hj,e,mem_univ _,u,rfl⟩,(ring_columns hk hl e (cal.safe hj) u).trans
    (mem_filter.mp he).2⟩

theorem pool_rates (H : Thin L r w h) (hn : 2048 ≤ n+1) (hd : 1 ≤ d)
    (ht : 2 * (((m+1:ℕ):ℝ) * w * r^2) ≤ Real.log (9/7)) (Y : Finset (Site L)) :
    ∑ z ∈ Bits.group space (pool cal hk n L) Y, localRate r w h z ≤ 2*Real.log (9/7) := by
  rw [by_bond cal hk H.large,launches_sum hk H.large _ (fun _ h => cal.safe h)]
  have hc : (cal.layers.card:ℝ) ≤ ((m+1:ℕ):ℝ) := by
    exact_mod_cast (card_le_univ cal.layers).trans_eq (Fintype.card_fin _)
  have hv : ((versions Y).card:ℝ) ≤ 2 := by exact_mod_cast versions_card H.large Y
  have he := bellRate_bounds H.lower H.upper r hn hd
  have hw : 0 < w := by linarith [H.lower]
  have hp := (by positivity : 0 ≤ w*r^2/2).trans he.1
  calc
    _ ≤ ((m+1:ℕ):ℝ) * (2 * (2*w*r^2)) := by gcongr; exact he.2
    _ ≤ _ := by linarith only [ht]

end Mott.Short
