module

public import Sweep.CanonicalMoment
public import Mott.Thin

/-! # Physical activity budget with a particle-number mark -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott.Short
set_option synthInstance.maxSize 512


open Sweep.Cluster
variable {S : Type} [Fintype S] [DecidableEq S] {L K p n m : ℕ} {r h w β : ℝ}


variable [NeZero K]

def space (z : Film S K n m) := (support z).image Prod.snd

theorem mem_space {z : Film S K n m} {x : S} :
    x ∈ space z ↔ ∃ j, (j,x) ∈ support z := by
  constructor
  · intro h
    obtain ⟨⟨j,a⟩,ha,e⟩ := mem_image.mp h
    change a = x at e
    exact ⟨j,e ▸ ha⟩
  · rintro ⟨j,h⟩
    exact mem_image.mpr ⟨(j,x),h,rfl⟩

def cost (z : Film S K n m) : ℝ := ((space z).card + (excess z:ℝ)) / 2

def raised (m : ℕ) (w h : ℝ) := h + 1 / (2 * (((m+1:ℕ):ℝ) * w))

theorem raised_bound (m : ℕ) (hw : 512 ≤ w) (hh : |h| ≤ 1/8) :
    |raised m w h| ≤ 3/8 := by
  have hb : 512 ≤ ((m+1:ℕ):ℝ) * w :=
    hw.trans (le_mul_of_one_le_left (by linarith) (by exact_mod_cast Nat.succ_pos m))
  unfold raised
  refine (abs_add_le _ _).trans ?_
  rw [abs_of_pos (by positivity : 0 < 1 / (2 * (((m+1:ℕ):ℝ) * w)))]
  apply (add_le_add_left hh _).trans
  have he := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 2*512)
    (mul_le_mul_of_nonneg_left hb zero_le_two)
  linarith

theorem raised_charge (H : Thin L r w h) (z : Film (Site L) K n m) :
    Sweep.Cluster.charge space (fun z => localRate r w h z * Real.exp (cost z)) z ≤
      localRate r w (raised m w h) z * Real.exp (support z).card := by
  have hw : 0 < w := by linarith [H.lower]
  have he : ((m+1:ℕ):ℝ)*w*(raised m w h - h) = 1/2 := by
    unfold raised
    rw [add_sub_cancel_left]
    field_simp
  unfold Sweep.Cluster.charge localRate
  rw [closed_shift _ h (raised m w h),elapsed_eq,he,mul_assoc,mul_assoc,
    ← Real.exp_add,← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (H.nonneg z)
  have hs : ((space z).card:ℝ) ≤ (support z).card := Nat.cast_le.mpr card_image_le
  unfold cost
  linarith

theorem space_fee (H : Thin L r w h) (hh : |h| ≤ 1/8) (x : Site L) :
    fee space (fun z => localRate r w h z * Real.exp (cost z))
        ((particles L K n m).objects univ) x ≤
      ((m+1:ℕ):ℝ) * Thin.intensity m r := by
  let F := particles L K n m
  let f := fun z : Film (Site L) K n m =>
    localRate r w (raised m w h) z * Real.exp (support z).card
  have H' : Thin L r w (raised m w h) :=
    { H with center := raised_bound m H.lower hh }
  have hn (z) : 0 ≤ f z := mul_nonneg (H'.nonneg z) (Real.exp_pos _).le
  calc
    _ ≤ ∑ z ∈ F.objects univ, ∑ j : Fin (m+1), if (j,x) ∈ F.supp z then f z else 0 := by
      refine sum_le_sum fun z _ => ?_
      have ha (j : Fin (m+1)) : 0 ≤ (if (j,x) ∈ F.supp z then f z else 0) := by
        split; exact hn _; exact le_rfl
      split
      · rename_i hx
        obtain ⟨j,hj⟩ := mem_space.mp hx
        have he : (j,x) ∈ F.supp z := hj
        refine (raised_charge H z).trans ?_
        exact (show f z ≤ _ from by
          simpa only [ite_eq_left he] using single_le_sum (fun i _ => ha i) (mem_univ j))
      · exact sum_nonneg fun _ _ => ha _
    _ = ∑ j : Fin (m+1), ∑ z ∈ F.hits univ (j,x), f z := by
      rw [sum_comm]
      simp only [Catalogue.hits,sum_filter]
    _ ≤ ∑ _ : Fin (m+1), Thin.intensity m r :=
      sum_le_sum fun j _ => H'.dilute _ (j,x)
    _ = _ := by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

theorem intensity_small (hw : 512 ≤ w)
    (ht : ((m+1:ℕ):ℝ)*w*r^2 ≤ 512*strength^2) :
    ((m+1:ℕ):ℝ) * Thin.intensity m r ≤ 1/2 := by
  let M := ((m+1:ℕ):ℝ)
  have he : M * Real.exp (-M) ≤ 1 := by
    rw [Real.exp_neg,← div_eq_mul_inv,div_le_one (Real.exp_pos _)]
    linarith [Real.add_one_le_exp M]
  have hr : M * (r/strength)^2 ≤ 1 := by
    rw [div_pow,← mul_div_assoc,div_le_one (pow_pos strength_pos _)]
    have h := mul_le_mul_of_nonneg_left hw (mul_nonneg (Nat.cast_nonneg
      (α := ℝ) (m+1)) (sq_nonneg r))
    unfold M
    linarith
  unfold Thin.intensity
  unfold M at he hr
  linarith

end Mott.Short
