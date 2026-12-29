module

public import Sweep.Bits
public import Sweep.GeoExterior

/-! # The exact mass on an exterior star of the path -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Sweep.Geo
set_option synthInstance.maxSize 512


open Sweep.Bits
variable {E : Type} [DecidableEq E] {T B : Finset ℕ} {g : ℕ → E} {C : Finset E}

def coin (_ : E) := p

omit [DecidableEq E] in
theorem coin_valid : Valid (coin : E → ℝ) := fun _ => ⟨ppos.le,by unfold coin; linarith [pq,qpos]⟩

def mask (P : Prop) (e : E) (C : Finset E) : ℝ := if e ∈ C ↔ P then 1 else 0

theorem mask_local (P : Prop) (e : E) : Reads {e} (mask P e) := by
  intro A B he
  simp only [mask,he e (mem_singleton_self e)]

theorem mask_nonneg (P : Prop) (e : E) (C : Finset E) : 0 ≤ mask P e C :=
  ite_nonneg zero_le_one le_rfl

theorem mask_one {P : Prop} {e : E} (he : e ∈ C ↔ P) : mask P e C = 1 := ite_eq_left he

theorem mask_avg [Fintype E] (P : Prop) (e : E) :
    avg coin univ (mask P e) = if P then p else q := by
  rw [(mask_local P e).restrict coin (subset_univ _),← insert_empty_eq e,toss _ (notMem_empty _),empty,empty]
  by_cases he : P <;> simp [he,coin,mask]
  linarith [pq]

def test (T : Finset ℕ) (g : ℕ → E) (B : Finset ℕ) (C : Finset E) :=
  ∏ i ∈ T, mask (i ∈ B) (g i) C

def star (T : Finset ℕ) (g : ℕ → E) (C : Finset E) :=
  test T g ∅ C + (∑ i ∈ T, test T g {i} C) +
    ∑ i ∈ starts T 2, test T g {i,i+2} C * (1/2)

theorem test_nonneg (T : Finset ℕ) (g : ℕ → E) (B : Finset ℕ) (C : Finset E) :
    0 ≤ test T g B C := prod_nonneg fun _ _ => mask_nonneg _ _ _

theorem star_nonneg (T : Finset ℕ) (g : ℕ → E) (C : Finset E) : 0 ≤ star T g C :=
  add_nonneg (add_nonneg (test_nonneg _ _ _ _) (sum_nonneg fun _ _ => test_nonneg _ _ _ _))
    (sum_nonneg fun _ _ => mul_nonneg (test_nonneg _ _ _ _) (by norm_num))

theorem star_local (T : Finset ℕ) (g : ℕ → E) : Reads (T.image g) (star T g) := by
  intro C D h
  have ht (B : Finset ℕ) : test T g B C = test T g B D := by
    refine prod_congr rfl fun i hi => ?_
    apply mask_local
    intro z hz
    exact h z (by rw [mem_singleton.mp hz]; exact mem_image_of_mem _ hi)
  simp only [star,ht]

theorem test_one (h : ∀ i ∈ T, g i ∈ C ↔ i ∈ B) : test T g B C = 1 :=
  prod_eq_one fun i hi => mask_one (h i hi)

variable [Fintype E]

theorem test_avg (hg : Set.InjOn g T) (hb : B ⊆ T) :
    avg coin univ (test T g B) = p^B.card * q^(T.card - B.card) := by
  unfold test
  rw [Bits.product _ _ _ (fun i => {g i}) (fun i => mask (i ∈ B) (g i))
    (fun i _ => mask_local _ _) (fun i hi j hj h => by
      simpa using (show g i ≠ g j from fun h' => h (hg hi hj h')))]
  simp only [mask_avg]
  rw [← prod_filter_mul_prod_filter_not T (· ∈ B)]
  have he : T.filter (· ∈ B) = B := by ext i; simp [and_iff_right_of_imp (show i ∈ B → i ∈ T from @hb i)]
  have he' : T.filter (· ∉ B) = T \ B := by ext; simp
  rw [he,he']
  congr 1
  · rw [← prod_const]
    exact prod_congr rfl fun _ hi => ite_eq_left hi
  rw [← card_sdiff_of_subset hb,← prod_const]
  exact prod_congr rfl fun _ hi => ite_eq_right (mem_sdiff.mp hi).2

theorem star_avg (hg : Set.InjOn g T) :
    avg coin univ (star T g) = chance T.card (starts T 2).card := by
  have h₁ (i : ℕ) (hi : i ∈ T) : avg coin univ (test T g {i}) = p * q^(T.card - 1) := by
    rw [test_avg hg (singleton_subset_iff.mpr hi),card_singleton,pow_one]
  have h₂ (i : ℕ) (hi : i ∈ starts T 2) :
      avg coin univ (test T g {i,i+2}) = p^2 * q^(T.card - 2) := by
    obtain ⟨hi,hj⟩ := mem_filter.mp hi
    rw [test_avg hg (insert_subset hi (singleton_subset_iff.mpr hj)),
      card_pair (by omega : i ≠ i+2)]
  unfold star
  rw [avg_add,avg_add,test_avg hg (empty_subset _),avg_sum _ _ _ (fun i => test T g {i}),
    avg_sum _ _ _ (fun i C => test T g {i,i+2} C * (1/2))]
  simp only [avg_right]
  rw [sum_congr rfl h₁, sum_congr rfl (fun i hi => congrArg (· * (1/2)) (h₂ _ hi))]
  simp only [sum_const,nsmul_eq_mul,card_empty,pow_zero,Nat.sub_zero,chance]
  ring

end Sweep.Geo
