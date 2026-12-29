module

public import Sweep.TwinTransport

/-! # Paired readings on the full permutation or every pair of cycles -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Wind.Twin
set_option synthInstance.maxSize 512

variable {S A : Type} [Fintype S] [DecidableEq S] [Fintype A] {K p n m : ℕ}
variable {A' : Type} [Fintype A']


def groups (b : Bool) (σ : Perm A) : Finset (Finset A) :=
  if b then {univ} else loops σ

def statistic (b : Bool) (d : A → ℝ) (σ : Perm A) :=
  ∑ C ∈ groups b σ, (∑ x ∈ C, d x)^2

@[simp] theorem stat_false (d : A → ℝ) (σ : Perm A) :
    statistic false d σ = self d σ := rfl

@[simp] theorem stat_true (d : A → ℝ) (σ : Perm A) :
    statistic true d σ = (∑ x, d x)^2 := by simp [statistic,groups]

def picks (b : Bool) (σ : Wiring p) : Finset (Pick p) := groups b σ ×ˢ groups b σ

variable (b : Bool)

theorem stat_conj (π τ : Wiring p) (d : Vector p) :
    (∑ C ∈ picks b (τ⁻¹ * π * τ), meter (tags C τ d) start finishAt) =
      statistic b d π ^ 2 := by
  have h : statistic b (d ∘ τ) (τ⁻¹ * π * τ) = statistic b d π := by
    cases b
    · exact self_conj _ _ _
    simp only [stat_true,Function.comp_apply,Equiv.sum_comp τ d]
  rw [← h,picks,sum_product,sq,statistic,sum_mul_sum]
  rfl

omit [DecidableEq S] in
theorem dial_stat (hp : p ≤ K) (δ : S → S → ℝ) (z : Film S K n m) (π : Reel p n m) :
    statistic b (filmD hp δ z) (dial π) = statistic b (routeD hp δ z π) (Mott.turn π) := by
  cases b
  · exact dial_self hp _ _ _
  rw [stat_true,stat_true,Full.route_sum]

def measured (b : Bool) (J : Family S p) :=
  (∑ σ : Wiring p, ∑ C ∈ picks b σ, ∑ x : Config S p,
    J C (x,start) (x ∘ σ,finishAt)) / (p.factorial:ℝ)

theorem read_factor (π τ : Wiring p) (d : Vector p) :
    (∑ σ : Wiring p, ∑ C ∈ picks b σ, factor C π d τ (τ * σ) start finishAt) =
      statistic b d π ^ 2 := by
  rw [sum_eq_single_of_mem (τ⁻¹ * π * τ) (mem_univ _)]
  · simp only [factor,← mul_assoc,mul_inv_cancel,one_mul,ite_true]
    exact stat_conj b π τ d
  intro σ _ hn
  have hh : π * τ ≠ τ * σ := by
    intro he
    exact hn (by rw [mul_assoc,he,inv_mul_cancel_left])
  simp only [factor,ite_eq_right hh,sum_const_zero]

omit [DecidableEq S] in
theorem read_frame (R : Record S A) (π : A → Wiring p) (d : A → Vector p)
    (u : Occ S p) (τ : Wiring p) :
    (∑ σ : Wiring p, ∑ C ∈ picks b σ, transfer R π d C ((u,τ),start) ((u,τ*σ),finishAt)) =
      ∑ z, R.part u u z * statistic b (d z) (π z) ^ 2 := by
  simp only [transfer,of_apply]
  conv_lhs =>
    enter [2,σ]
    rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  simp only [← mul_sum,read_factor b]

theorem measured_eq {R : Record S A} {π : A → Wiring p} {d : A → Vector p}
    (J : Family S p) (he : ∀ C, transfer R π d C = framed (J C)) :
    measured b J = ∑ u : Occ S p, ∑ z, R.part u u z * statistic b (d z) (π z) ^ 2 := by
  have hu (σ : Wiring p) (C : Pick p) :
      (∑ x : Config S p, J C (x,start) (x ∘ σ,finishAt)) =
        ∑ u, ∑ τ, transfer R π d C ((u,τ),start) ((u,τ*σ),finishAt) := by
    rw [he,sum_places]
    rfl
  have ht (σ : Wiring p) :
      (∑ C ∈ picks b σ, ∑ x : Config S p, J C (x,start) (x ∘ σ,finishAt)) =
        ∑ u, ∑ τ, ∑ C ∈ picks b σ, transfer R π d C ((u,τ),start) ((u,τ*σ),finishAt) := by
    simp only [hu]
    rw [sum_comm]
    exact sum_congr rfl fun u _ => sum_comm
  rw [measured]
  simp_rw [ht]
  rw [sum_comm,sum_div]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_comm]
  simp_rw [read_frame b]
  rw [sum_const,card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))]

def meshed (p n m : ℕ) (δ : S → S → ℝ) (B : Matrix S S ℝ) (h t : ℝ) : Family S p :=
  fun C => (addJet δ C (slice p h B t) ^ (n+1)) ^ (m+1)

theorem mesh_square (hp : p ≤ K) (n m : ℕ) (δ : S → S → ℝ)
    (B : Matrix S S ℝ) (h t : ℝ) :
    measured b (meshed p n m δ B h t) =
      ∑ z : Film S K n m, canonW p B h t z *
        (spool hp z).eval (fun π => statistic b (filmD hp δ z) (dial π) ^ 2) := by
  rw [measured_eq b (meshed p n m δ B h t) (fun C => show_jet hp δ C B h t n m)]
  conv_lhs =>
    enter [2,u]
    rw [← windTogether.sum_comp]
  simp only [Fintype.sum_prod_type,symm_apply_apply,show_part]
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  rw [sum_comm,Weighted.eval,mul_sum]
  refine sum_congr rfl fun π _ => ?_
  rw [dial_stat]
  have hx := part_diag (period K n m B h t) p z (fun _ => (spool hp z).w π *
    (statistic b (routeD hp δ z π) (Mott.turn π) ^ 2))
  simp only [mul_assoc]
  exact hx

theorem actual_square (hp : p ≤ K) (n m : ℕ) (δ : S → S → ℝ)
    {B : Matrix S S ℝ} (h w : ℝ) (hb : ∀ x y, 0 ≤ B x y)
    (ht : 0 ≤ w / ((n+1:ℕ):ℝ)) :
    (actual hp n m h hb ht).eval (fun a => statistic b (filmD hp δ a.1) (dial a.2) ^ 2) =
      measured b (meshed p n m δ B h (w / ((n+1:ℕ):ℝ))) /
        symTrace (mesh p (m+1) (n+1) h w B) := by
  rw [actual_eval,fixed_eval,fixed_total hp,mesh_square b hp]

end Mott.Wind.Twin
