module

public import Sweep.OrbitLevel
public import Sweep.ArcEnergy

/-! # Control of an arbitrary set of coloured sources on each open row -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott
set_option synthInstance.maxSize 512

variable {E U Ω : Type} {n m k L : ℕ}

open BoxGrid Chime
open scoped Fin.NatCast
variable {ι : Type} [DecidableEq ι] {p N M H B R W a d b K S : ℕ}
  {x y X Z : Point} {z v : Port p N M} {i : Fin (M+1)}
  {T E₀ P : Finset (Port p N M)} {c : Toss ι} {Y : Survey (Port p N M)}

namespace Atlas
variable {F : Atlas ι p N M H} {A : Point → Prop}

variable {ℓ : Layout H} {G : ℕ → Point → Prop} {U : Finset Point}

variable {C : ℕ}

def plain (T : Finset (Port p N M)) : Survey (Port p N M) :=
  ⟨T,N,0,fun _ _ => False⟩

theorem unlocked {g : Perm (Port p N M)} : ¬(plain T).locked g v := by
  rintro ⟨u,_,j,hj,hj',_⟩
  have hh : (plain T).stops g u ≤ 0 := (plain T).bound g u
  rw [Survey.length,Nat.eq_zero_of_le_zero hh,zero_mul] at hj'
  omega

theorem plain_transfer (ht : T ⊆ P) (hp : OnCuts P) :
    F.FreeTransfer c (plain T) (plain ∅) P P :=
  ⟨rfl,fun _ hz => hp _ (ht hz),Subset.rfl,hp,fun h => ⟨h.1,unlocked⟩⟩

theorem blank (F : Atlas ι p N M H) (ℓ : Layout H) :
    F.OpenInspect ℓ.B ℓ.K (plain ∅) ∧ Room H ℓ.B ℓ.K (plain ∅ : Survey (Port p N M)) := by
  have := ℓ.speed
  have := ℓ.gap
  refine ⟨⟨rfl,Nat.succ_pos _,by change 0*ℓ.B+3 ≤ H; omega,
    fun z hz => (notMem_empty z hz).elim, fun hh => (Nat.lt_irrefl 0 hh).elim,?_⟩,
    ℓ.speed,ℓ.room,ℓ.gap,?_⟩
  · intro X; exact (card_filter_le _ _).trans (card_empty.le.trans (Nat.zero_le _))
  change 0*ℓ.B+8*ℓ.B ≤ H; omega

variable [Fintype ι] (I : Current (plain T) F.machine P c)

def center (F : Atlas ι p N M H) (ℓ : Layout H)
    (I : Current (plain T) F.machine P c) (G : ℕ → Point → Prop) (i : Fin (M+1)) :=
  meanLevel H ℓ.B ℓ.b ℓ.d ℓ.h G (F.stays (plain T) P c i) (F.value I i) ℓ.o

variable {V : Finset E} {f : E → Point} {D : ℝ}

theorem free_terrain (ht : T ⊆ P) (hp : OnCuts P) (hi : i ≠ 0) :
    Terrain H ℓ.B (F.strip_forest ℓ A P c 0) (F.stays (plain T) P c i) (F.value I i)
      (F.bill I i) (travelCost ℓ.B ℓ.a) :=
  (plain_transfer ht hp).terrain (blank F ℓ).1 (blank F ℓ).2
    (fun _ h => strip_forest_fit h i hi) I hp

theorem centered_row (ht : T ⊆ P) (hp : OnCuts P) (hi : i ≠ 0)
    (hd : 0 ≤ D) (hs : ℓ.light D V (parent H ∘ f))
    (hf : ∀ v ∈ V, F.sampleAt ℓ (plain T) P c (F.strip_forest ℓ A P c) i (f v)) :
    ∑ v ∈ V, (F.value I i (f v) - F.center ℓ I (F.strip_forest ℓ A P c) i)^2 ≤
      ℓ.cost * D * (2 * P.card) := by
  have hh : rowDebit I i ≤ 2 * (P.card:ℝ) :=
    (single_le_sum (f := rowDebit I) (fun j _ => sum_nonneg fun _ _ => I.debit_nonneg _)
      (mem_univ i)).trans ((total_rows I).trans (mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr (card_le_card ht)) zero_le_two))
  exact (free_terrain I ht hp hi).centered ℓ.side ℓ.scale ℓ.growth (ℓ.layer _ _)
    hd hs hf (fun U => (bill_sum I i U).trans hh)

end Atlas
end Mott
