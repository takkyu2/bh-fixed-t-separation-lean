module

public import Sweep.PDLink
public import Sweep.PDEwens

/-! # Extracting a mixed moment from successor orders with non-singleton blocks -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Marks
set_option synthInstance.maxSize 512

open PD3 PD3.Ewens
variable {I : Type} [Fintype I] [DecidableEq I] {d : I → ℕ}
  {p r k : ℕ} {f : Wiring p} {e : Fin r ≃ PD3.Draw d} {Y : PD3.Draw d → Fin p}


def aligned (d : I → ℕ) (f : Wiring p) (Y : PD3.Draw d → Fin p) :=
  ∀ i a b, f.SameCycle (Y ⟨i,a⟩) (Y ⟨i,b⟩)

omit [Fintype I] [DecidableEq I] in
theorem aligned_long (hd : ∀ i, 2 ≤ d i) (ht : aligned d f Y)
    (ha : Apart (Y ∘ e) k f) (j : Fin r) : Long k f ((Y ∘ e) j) := by
  have hs : ∃ z : PD3.Draw d, z ≠ e j ∧ f.SameCycle (Y (e j)) (Y z) := by
    obtain ⟨i,a⟩ := e j
    have hi := hd i
    let b : Fin (d i) := ⟨0,by omega⟩
    let c : Fin (d i) := ⟨1,by omega⟩
    by_cases h : a = b
    · subst a; exact ⟨⟨i,c⟩,by simp [b,c],ht _ _ _⟩
    exact ⟨⟨i,b⟩,by simp [Ne.symm h],ht _ _ _⟩
  obtain ⟨z,hz,h⟩ := hs
  refine ha.same_long (j := e.symm z) (fun he => hz ?_) ?_
  · rw [he,apply_symm_apply]
  simpa only [Function.comp_apply,apply_symm_apply] using h

def blockRead (e : Fin r ≃ PD3.Draw d) (k : ℕ) (f : Wiring p) (Y : PD3.Draw d → Fin p) :=
  ∑ ρ ∈ choices (proj d) univ, outcome (Y ∘ e) k (e.symm.permCongr ρ) f

theorem block_exact (hx : Function.Injective (Y ∘ e)) (k : ℕ) :
    blockRead e k f Y = flag ((∀ j, Long k f ((Y ∘ e) j)) ∧ aligned d f Y) := by
  obtain ⟨τ,ht,hu⟩ := order_unique hx f
  obtain ⟨ρ,rfl⟩ := e.symm.permCongr.surjective τ
  have he : ρ ∈ choices (proj d) univ ↔ aligned d f Y := by
    simp only [blocks,aligned,order_transfer e ht hx]
  have hw (σ) (hne : σ ≠ ρ) : outcome (Y ∘ e) k (e.symm.permCongr σ) f = 0 :=
    flag_zero fun h => hne (e.symm.permCongr.injective (hu _ h.2.2))
  by_cases hh : aligned d f Y
  · rw [blockRead,sum_eq_single_of_mem ρ (he.mpr hh) (fun σ _ => hw σ),outcome]
    simp [hx,ht,hh]
  rw [blockRead,sum_eq_zero fun σ hs => hw σ (fun hh' => hh (he.mp (hh' ▸ hs)))]
  simp [flag,hh]

theorem block_error (hd : ∀ i, 2 ≤ d i) (e : Fin r ≃ PD3.Draw d) (k : ℕ)
    (f : Wiring p) (Y : PD3.Draw d → Fin p) :
    |blockRead e k f Y - flag (aligned d f Y)| ≤ flag (¬ Apart (Y ∘ e) k f) := by
  by_cases ha : Apart (Y ∘ e) k f
  · rw [block_exact ha.inj,show ((∀ j, Long k f ((Y ∘ e) j)) ∧ aligned d f Y) ↔
      aligned d f Y from and_iff_right_of_imp fun h => aligned_long hd h ha,sub_self,abs_zero]
    exact flag_nonneg _
  rw [flag_one ha]
  by_cases hx : Function.Injective (Y ∘ e)
  · rw [block_exact hx]
    unfold flag; split <;> split <;> norm_num
  simp only [blockRead,outcome,hx,false_and,flag_zero not_false,sum_const_zero,zero_sub,abs_neg,
    abs_of_nonneg (flag_nonneg _)]
  exact (flag_unit _).2

end Mott.Marks
