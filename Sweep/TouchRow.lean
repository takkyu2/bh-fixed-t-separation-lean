module

public import Sweep.TouchNoise

/-! # Row errors on the large comparison component and on the omitted small cycles -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Wind.Resolvent
set_option synthInstance.maxSize 512

variable {α : Type} [Fintype α] {f g : Perm α} {x y z a b : α}
  {B P C : Finset α} {q d : α → ℝ}

variable {ι : Type} [Fintype ι] [DecidableEq ι] (D : Switches ι α)
  {i : ι} {c : Toss ι}


variable {d : Toss ι} {U : Finset α}

open Sweep.Chain
variable {L Q m : ℕ} [NeZero L] {s : α → Site L} {u : α → ℝ}

open Sweep.Current Sweep.Bose
variable {q₃ : Axis → α → ℝ} {R δ : ℝ} {j : Axis}

variable {ρ : ℝ} {F : ℕ}

variable {κ : ℝ}

open Spray
variable (S : Spray α) {J N t k n : ℕ} {r η : ℝ}

open TestSet




omit [Fintype ι] in
theorem touch_mean (A C : Finset α) :
    0 ≤ averageOn (meets D A) C ∧ averageOn (meets D A) C ≤ 1 := by
  change 0 ≤ bridges D A C / #C ∧ bridges D A C / #C ≤ 1
  exact ⟨div_nonneg (bridges_nonneg D _ _) (Nat.cast_nonneg _),
    div_le_one_of_le₀ (bridges_le D _ _) (Nat.cast_nonneg _)⟩

omit [Fintype ι] in
theorem touch_diag (hb : D.Built) {A : Finset α} (hA : #A ≤ F)
    (hρ : C = ∅ ∨ (F:ℝ) ≤ ρ*#C) (hp : 0 ≤ ρ) :
    |0 - averageOn (meets D A) C * #A| ≤ ρ * #A := by
  rw [zero_sub,abs_neg,abs_of_nonneg (mul_nonneg (touch_mean D A C).1 (Nat.cast_nonneg _))]
  refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rcases C.eq_empty_or_nonempty with hc|hc
  · simpa [averageOn,hc] using hp
  apply (div_le_iff₀ (by exact_mod_cast hc.card_pos : (0:ℝ) < #C)).mpr
  exact (bridges_swap D hb A C).trans_le ((bridges_le D C A).trans
    ((Nat.cast_le.mpr hA).trans (hρ.resolve_left hc.ne_empty)))

omit [Fintype ι] in
theorem touch_on (A : Finset α) (hs : U ⊆ C) :
    flow (drain (meets D A) C) U = bridges D A U - averageOn (meets D A) C * #U := by
  rw [flow,sum_congr rfl (fun z hz => show drain (meets D A) C z =
    meets D A z - averageOn (meets D A) C from ite_eq_left (hs hz)),
    sum_sub_distrib,sum_const,nsmul_eq_mul,mul_comm (#U:ℝ)]
  rfl

omit [Fintype ι] in
theorem touch_off (A C : Finset α) (hu : #U ≤ m) :
    |bridges D A U - averageOn (meets D A) C * #U| ≤ (m:ℝ) := by
  have ho : (#U:ℝ) ≤ m := by exact_mod_cast hu
  obtain ⟨hn,ht⟩ := touch_mean D A C
  exact abs_sub_le_iff.mpr ⟨(sub_le_self _
    (mul_nonneg hn (Nat.cast_nonneg _))).trans ((bridges_le D _ _).trans ho),
    (sub_le_self _ (bridges_nonneg D _ _)).trans
      ((mul_le_of_le_one_left (Nat.cast_nonneg _) ht).trans ho)⟩

omit [Fintype ι] in
theorem touch_arc (hc : mesh (D.run c) P = B) (he : corePart D m B = C)
    (hy : y ∈ P) (A : Finset α) (D' : Switches ι α) :
    let J := shard (D.run c) P y
    |bridges D' A J - averageOn (meets D' A) C * #J| ≤
      |flow (drain (meets D' A) C) J| + m := by
  intro J
  by_cases h : y ∈ C
  · have hs : J ⊆ C := by
      intro z hz
      refine follow h (mem_shard.mp hz).same ?_
      subst C
      exact fun w => ((core_isolated D hc m).2.1 w).mpr
    rw [touch_on D' A hs]
    exact le_add_of_nonneg_right (Nat.cast_nonneg _)
  refine (touch_off D' A C ?_).trans (le_add_of_nonneg_left (abs_nonneg _))
  have hh : y ∈ B \ corePart D m B := mem_sdiff.mpr
    ⟨hc ▸ marked _ _ hy,by rwa [he]⟩
  refine (card_le_card ?_).trans (short_excluded D hc hh)
  exact fun _ hz => mem_loop.mpr (mem_shard.mp hz).same

end Mott.Wind.Resolvent
