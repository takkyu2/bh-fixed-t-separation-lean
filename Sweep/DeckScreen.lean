module

public import Sweep.DeckRead

/-! # Locality of the dependence on the chosen cycle -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott.Wind.Signal
set_option synthInstance.maxSize 512

open BoxGrid Chime Atlas

variable {L H R n m p d N M κ l₀ : ℕ} [NeZero L]
  {X Y x y : Point} {i : Axis} {s t δ : Site L} {ℓ : Layout H}
  {τ : Type} {K : ℕ} [NeZero K] [NeZero p] [Fintype τ] [DecidableEq τ]
  {B : Book (Fin (κ+1) × τ) L K n m p d} {j : B.Mark} {b : Fin (κ+1)}
  {v v' : Port p n m} {l l' : Stamp n m} {a a' : Fin ((κ+1)*p)}
  {α : Stamp N M ≃ τ} {h k : Stamp N M} {E : Weeks κ l₀ m}
  {t₀ : Fin (N+1)} {i₀ : Fin (M+1)}

variable (D : Signal B)

variable {T V k₀ a₀ : ℕ} {f : Site T → Fin ((κ+1)*p)} {u q : Site T} {word : List (Ringing T)}
  {histo : Stamp N M → Chime T} {P : Picker B.Mark (Stamp N M)} {ρ : ℝ}

variable {A : Deck B N M l₀}

variable {U U' Z Z' : Finset (Port p n m)} {e e' : Samples ℓ}
  {J₁ J₂ : Finset (Samples ℓ)}

def screenOn (A : Deck B N M l₀) (ℓ : Layout H) (s : Site L) :=
  (nearby 1 s).biUnion (D.keyOn A H ℓ.B)

theorem row_screen_size (A : Deck B N M l₀) (ℓ : Layout H) (s : Site L) :
    ((D.screenOn A ℓ s).card : ℝ) ≤ screenCost ℓ := by
  refine (Cert.union_size (nearby 1 s) _ (D.row_key_size A H ℓ.B)).trans ?_
  exact mul_le_mul_of_nonneg_right (nearby_le _ _) (by unfold keyCost vicinityVolume; positivity)

omit [NeZero L] in
theorem row_record_same (hz : Disjoint Z (D.screenOn A ℓ s)) (U : Finset (Port p n m))
    (ht : separation s t ≤ 16) :
    D.recordOn A ℓ t (U ∪ Z) = D.recordOn A ℓ t U :=
  Cert.hidden hz (fun _ h => mem_biUnion.mpr ⟨t,mem_filter.mpr ⟨mem_univ _,ht⟩,h⟩) U

theorem row_quality_same (hz : Disjoint Z (D.screenOn A ℓ s)) (U : Finset (Port p n m)) :
    D.qualityOn A ℓ (U ∪ Z) s = D.qualityOn A ℓ U s := by
  have he : D.PermitOn A ℓ (U ∪ Z) s ↔ D.PermitOn A ℓ U s := by
    constructor <;> intro h y hy t ht
    · have hr := h y hy t ht
      have := sep_triangle s y t
      rwa [D.row_record_same hz U (by omega : separation s y ≤ 16),
        D.row_record_same hz U (by omega : separation s t ≤ 16)] at hr
    have := sep_triangle s y t
    rw [D.row_record_same hz U (by omega : separation s y ≤ 16),
      D.row_record_same hz U (by omega : separation s t ≤ 16)]
    exact h y hy t ht
  simp [qualityOn,he]

theorem row_coeff_same (hz : Disjoint Z (D.screenOn A ℓ s)) (U : Finset (Port p n m))
    (ht : separation s t ≤ 1) : D.coeffOn A ℓ s t (U ∪ Z) = D.coeffOn A ℓ s t U := by
  rw [coeffOn,coeffOn,D.row_record_same hz U (by simp : separation s s ≤ 16),
    D.row_record_same hz U (by omega : separation s t ≤ 16)]

theorem row_quality_rates (A : Deck B N M l₀) (ℓ : Layout H) {C : ℝ} (hc : screenCost ℓ ≤ C) :
    Road.Rates (D.qualityOn A ℓ) C := by
  intro s
  refine Probe.increasing_of_steps (fun _ _ h => Nat.cast_le.mpr (D.row_quality_mono h A ℓ s)) ?_
  intro f J _
  refine le_trans (Cert.hits f J (D.screenOn A ℓ s) _ (by norm_num : (0:ℝ) ≤ 1) ?_ ?_) ?_
  · intro Z
    change (D.qualityOn A ℓ (Cert.merge J Z) s : ℝ) - _ ≤ _
    rw [Cert.merge_eq]
    exact (sub_le_self _ (Nat.cast_nonneg _)).trans (by exact_mod_cast D.row_quality_le A ℓ (J ∪ Z) s)
  · intro Z hz
    change (D.qualityOn A ℓ (Cert.merge J Z) s : ℝ) - _ = _
    rw [Cert.merge_eq,D.row_quality_same hz J,sub_self]
  rw [mul_one]
  exact (D.row_screen_size A ℓ s).trans hc

end Mott.Wind.Signal

