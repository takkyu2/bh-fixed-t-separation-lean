module

public import Mott.Panel
public import Mott.SlotTrace

/-! # A marked site in the actual closing permutation -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott.Marked
set_option synthInstance.maxSize 512


variable {S : Type} [Fintype S] [DecidableEq S] {p J L : ℕ}

def count (k : ℕ) (a : S) (x : Config S p) (σ : Wiring p) : ℝ :=
  ∑ j, if x j = a then flag (Long k σ j) else 0

def mass (k : ℕ) (σ : Wiring p) : ℝ := (∑ j, flag (Long k σ j)) / (p:ℝ)

theorem count_sum (k : ℕ) (x : Config S p) (σ : Wiring p) :
    ∑ a, count k a x σ = ∑ j, flag (Long k σ j) := by
  unfold count
  rw [sum_comm]
  simp

theorem orbit_conj (τ σ : Wiring p) (i : Fin p) :
    (orbit (τ * σ * τ⁻¹) (τ i)).card = (orbit σ i).card := by
  have he : (orbit σ i).image τ = orbit (τ * σ * τ⁻¹) (τ i) := by
    ext j
    obtain ⟨k,rfl⟩ := τ.surjective j
    simp [orbit, Perm.sameCycle_conj]
  rw [← he, card_image_of_injective _ τ.injective]

omit [Fintype S] in
theorem count_conj (k : ℕ) (a : S) (x : Config S p) (τ σ : Wiring p) :
    count k a x (τ*σ*τ⁻¹) = count k a (x ∘ τ) σ := by
  unfold count
  rw [← Equiv.sum_comp τ]
  simp only [Function.comp_apply,Long,orbit_conj]

omit [Fintype S] in
theorem count_change {K : LabelKernel S p} (hk : Anonymous K) (k : ℕ) (a : S)
    (x : Config S p) (τ : Wiring p) :
    ∑ σ : Wiring p, K (x ∘ τ) ((x ∘ τ) ∘ σ) * count k a (x ∘ τ) σ =
      ∑ σ : Wiring p, K x (x ∘ σ) * count k a x σ := by
  rw [← Equiv.sum_comp (MulAut.conj τ).toEquiv
    (fun σ : Wiring p => K x (x ∘ σ) * count k a x σ)]
  refine sum_congr rfl fun σ _ => ?_
  change _ = K x (x ∘ (τ * σ * τ⁻¹ : Wiring p)) * count k a x (τ * σ * τ⁻¹)
  have he : (x ∘ (τ * σ * τ⁻¹ : Wiring p)) ∘ τ = (x ∘ τ) ∘ σ := by
    ext i; simp
  rw [count_conj, ← hk x _ τ, he]

def localTrace (K : LabelKernel S p) (k : ℕ) (a : S) :=
  (∑ x, ∑ σ : Wiring p, K x (x ∘ σ) * count k a x σ) / p.factorial

def traceMass (K : LabelKernel S p) (k : ℕ) :=
  (∑ σ, insertedTrace K σ * mass k σ) / p.factorial

theorem local_slot {K : LabelKernel S p} (hk : Anonymous K) (k : ℕ) (a : S) :
    localTrace K k a = ∑ u, ∑ σ, wire K u u σ * count k a (place u) σ := by
  rw [localTrace, sum_places, sum_div]
  refine sum_congr rfl fun u _ => ?_
  simp_rw [count_change hk]
  have hp : (p.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
    mul_div_cancel_left₀ _ hp, sum_div]
  simp only [wire,div_mul_eq_mul_div]

theorem trace_avg (K : LabelKernel S p) (k : ℕ) :
    (∑ a, localTrace K k a) / p = traceMass K k := by
  simp only [localTrace, ← sum_div]
  rw [sum_comm, div_right_comm]
  unfold traceMass
  congr 1
  simp only [insertedTrace, mass, sum_mul]
  conv_rhs => rw [sum_comm]
  rw [sum_div]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm, sum_div]
  simp_rw [← mul_sum, count_sum, mul_div_assoc]

variable [NeZero p]

theorem member_bound (q : Tip S p) (k : ℕ) (a : S) :
    q.member k a ≤ count k a (place q.1) q.2 := by
  have h : ∀ j : Fin p, 0 ≤ if place q.1 j = a then flag (Long k q.2 j) else 0 :=
    fun _ => by split <;> first | exact flag_nonneg _ | exact le_rfl
  refine le_trans ?_ (single_le_sum (f := fun j =>
    if place q.1 j = a then flag (Long k q.2 j) else 0)
      (fun i _ => h i) (mem_univ (resident q.1 a)))
  by_cases ha : q.Seen a
  · rw [ite_eq_left (place_resident ha)]
    exact flag_mono And.right
  · simpa only [Tip.member, ha, false_and, flag, ite_false] using h (resident q.1 a)

theorem member_trace {K : LabelKernel S p} (hk : Anonymous K) (hp : ∀ x y, 0 ≤ K x y)
    (k : ℕ) (a : S) :
    (tips hp).unit.eval (fun q => q.member k a) ≤ localTrace K k a / symTrace K := by
  rw [← tips_total hp hk, Weighted.unit_eval, local_slot hk]
  apply div_le_div_of_nonneg_right _ (Weighted.total_nonneg _)
  refine ((tips hp).eval_mono (fun q _ => member_bound q k a)).trans_eq ?_
  simp only [Weighted.eval, tips, Fintype.sum_prod_type]

end Mott.Marked

