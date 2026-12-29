module

public import Sweep.StripSeason

/-! # Reversing the strip while retaining the exact exterior wiring -/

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

variable {ε q δ : ℝ}

variable {V : Finset Point}

variable {F' : Atlas ι p N M H} {e : Perm (Port p N M)}


structure Twin (F F' : Atlas ι p N M H) (e : Perm (Port p N M)) : Prop where
  names : F'.name = F.name
  homes : F'.home = F.home
  clock : ∀ z, (e z).1.2 = 0 ↔ z.1.2 = 0
  inside : ∀ i : Fin (M+1), i ≠ 0 → ∀ x, e (cut N i,x) = (cut N (-i),x)
  inverse : ∀ c, F'.machine.run c = e * (F.machine.run c)⁻¹ * e⁻¹

theorem Trial.sub (h : F.Trial ℓ A T) (ht : E₀ ⊆ T) : F.Trial ℓ A E₀ :=
  ⟨fun _ hz => h.listed _ (ht hz),fun _ hz => h.use _ (ht hz),
    fun _ hz _ hv => h.same _ (ht hz) _ (ht hv),(card_le_card ht).trans h.count,
    Sparse.mono h.light ht⟩

namespace Twin
variable (h : Twin F F' e)
include h

theorem symm : Twin F' F e⁻¹ := by
  refine ⟨h.names.symm,h.homes.symm,?_,?_,?_⟩
  · intro z; simpa using (h.clock (e⁻¹ z)).symm
  · intro i hi x
    apply e.injective
    rw [h.inside _ (neg_ne_zero.mpr hi),neg_neg]
    simp
  intro c
  rw [h.inverse]
  group

theorem cuts (hp : OnCuts P) : OnCuts (P.image e) := by
  intro z hz
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
  exact (h.clock w).mpr (hp w hw)

theorem marked (ht : F.Listed z) (hi : z.1.1 ≠ 0) :
    F'.Listed (e z) ∧ F'.box (e z) = F.box z ∧ (e z).1.1 = -z.1.1 := by
  have he : e z = (cut N (-z.1.1),z.2) := by
    convert h.inside _ hi z.2 using 2
    exact Prod.ext (Prod.ext rfl ht.cut) rfl
  rw [he]
  simp only [Listed,box,mark,loc,h.names,h.homes,cut,and_true]
  exact Prod.ext rfl ht.eq

theorem trial (ht : F.Trial ℓ A T) (hi : InStrip T) : F'.Trial ℓ A (T.image e) := by
  have hh (z) (hz : z ∈ T) := h.marked (ht.listed z hz) (hi z hz)
  refine ⟨?_,?_,?_,card_image_le.trans ht.count,
    Sparse.image ht.light (fun z hz => (hh _ hz).2.1)⟩
  · intro z hz
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hz
    exact (hh v hv).1
  · intro z hz
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hz
    rw [(hh v hv).2.1]
    exact ht.use v hv
  intro z hz v hv hn
  obtain ⟨z,hZ,rfl⟩ := mem_image.mp hz
  obtain ⟨v,hV,rfl⟩ := mem_image.mp hv
  rw [(hh _ hZ).2.1,(hh _ hV).2.1] at hn
  rw [(hh _ hZ).2.2,(hh _ hV).2.2,ht.same _ hZ _ hV hn]

theorem live (c : Toss ι) (z : Port p N M) :
    Live (F'.machine.run c) (P.image e) (e z) ↔ Live (F.machine.run c) P z := by
  constructor
  · rintro ⟨v,hv,hc⟩
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hv
    exact ⟨w,hw,by simpa [h.inverse,Perm.sameCycle_conj,Perm.sameCycle_inv] using hc⟩
  rintro ⟨v,hv,hc⟩
  exact ⟨_,mem_image_of_mem e hv,by simpa [h.inverse,Perm.sameCycle_conj,Perm.sameCycle_inv] using hc⟩

theorem late (ht : F.Trial ℓ A T) (hi : InStrip T) (hb : 2*(C+S) ≤ M)
    (he : ∀ z ∈ T, z.1.1.val ≤ C+S) : Late C S (T.image e) := by
  intro z hz
  obtain ⟨z,hZ,rfl⟩ := mem_image.mp hz
  rw [(h.marked (ht.listed _ hZ) (hi _ hZ)).2.2,Fin.val_neg']
  have h₁ : 0 < z.1.1.val := Nat.pos_of_ne_zero (fun h => hi _ hZ (Fin.ext h))
  have := he z hZ
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

end Twin
end Atlas
end Mott

