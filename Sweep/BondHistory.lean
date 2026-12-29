module

public import Sweep.ClockMargin

/-! # The Bernoulli comparison on charged histories at the physical filling -/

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
variable [NeZero K] [NeZero L] {d R : ℕ} {τ : Type} [Fintype τ] (cal : Calendar τ m d)
  (hk : 2 ≤ K) (P : MeshLaw p ((n+1)*(m+1)) (cubicRates L r) h (w/((n+1:ℕ):ℝ)))

omit [NeZero K] [NeZero L] [Fintype τ] in
theorem calendar_exists (hm : d ≤ m) :
    ∃ (J : Finset (Fin (m+1))) (C : Calendar ↥J m d), C.layersᶜ.card = d+1 := by
  obtain ⟨J,h₀,hJ,hb⟩ := slots hm
  let C : Calendar ↥J m d := ⟨⟨Subtype.val,Subtype.val_injective⟩,
    fun i hi => h₀ (hi ▸ i.property : (0 : Fin (m+1)) ∈ J),fun i => hJ _ i.property⟩
  have he : C.layers = J := by
    ext i
    rw [C.mem_layers]
    exact ⟨fun ⟨j,hj⟩ => hj ▸ j.property,fun h => ⟨⟨i,h⟩,rfl⟩⟩
  exact ⟨J,C,by rw [he,hb]⟩

theorem bond_history (hp : p ≤ K) (hl : 19 ≤ L) (H : Thin L r w h) (hh : |h| ≤ 1/8)
    (hn : 2048 ≤ n+1) (hd : 1 ≤ d) (hd' : d ≤ m+1)
    (ht : 2 * (((m+1:ℕ):ℝ) * w * r^2) ≤ Real.log (9/7))
    (hR : Geo.initialCost * Geo.ratio^(R+1) ≤ 1/8)
    (he : Thin.omitted m n d cal.layersᶜ.card r w ≤ Geo.toll R)
    (hq : ∀ q, sector K n m (cubicRates L r) h (w / ((n+1:ℕ):ℝ)) q ≤
      Catalogue.comparison * sector K n m (cubicRates L r) h (w / ((n+1:ℕ):ℝ)) 0)
    {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1/2) (x : Site L) :
    (P.histories K).eval (fun z => Neutral.weigh (Geo.hood L) space
      (fun y => a*(excess y:ℝ)) x R (pool cal hk n L) (pieces (cubicGraph L) z)) ≤
      Catalogue.comparison * Real.exp (1/2) := by
  rw [MeshLaw.histories,Weighted.unit_eval,div_le_iff₀ (P.histories_pos hp),
    history_eval P, P.histories_sector, sector_coeff (B := cubicRates L r) (supported_traffic _) P.diag]
  apply Neutral.canonical _ (Geo.torus hl) hR H.nonneg (pool_neutral cal hk H.large n)
    (pool_rates cal hk H hn hd ht)
  · intro q
    have e := hq q
    rw [sector_coeff (B := cubicRates L r) (supported_traffic _) P.diag,
      sector_coeff (B := cubicRates L r) (supported_traffic _) P.diag] at e
    exact e
  · exact fun y => (omit_charge cal hk H hh hd' ha ha' y).trans he

end Mott.Short
