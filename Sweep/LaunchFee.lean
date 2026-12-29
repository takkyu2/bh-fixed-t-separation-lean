module

public import Sweep.Activity
public import Mott.WindowGas

/-! # The two-hop contribution to a fixed spatial neighborhood -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott.Short
set_option synthInstance.maxSize 512


open Sweep.Cluster
variable {S : Type} [Fintype S] [DecidableEq S] {L K p n m : ℕ} {r h w β : ℝ}


variable [NeZero K] {d : ℕ} {J : Finset (Fin (m+1))}

theorem ring_columns (hk : 2 ≤ K) (hl : 3 ≤ L) (e : Edge L)
    {j : Fin (m+1)} (hj : room d j) (u : Detail n d) :
    space (ringFilm hk e j u) = {src e,dst e} := by
  ext x
  rw [mem_space,ring_support hk hl e hj]
  have h : j ∈ Icc j (bell e j u).b.1 :=
    mem_Icc.mpr ⟨le_rfl,layer_le_of_serial (bell_later e hj u).le⟩
  exact ⟨fun ⟨_,he⟩ => (mem_product.mp he).2,fun he => ⟨j,mem_product.mpr ⟨h,he⟩⟩⟩

def toll (r w h : ℝ) (z : Film (Site L) K n m) :=
  Sweep.Cluster.charge space (fun y => localRate r w h y * Real.exp (cost y)) z

theorem toll_nonneg (H : Thin L r w h) (z : Film (Site L) K n m) :
    0 ≤ toll r w h z :=
  mul_nonneg (mul_nonneg (H.nonneg z) (Real.exp_pos _).le) (Real.exp_pos _).le

theorem toll_formula (H : Thin L r w h) (z : Film (Site L) K n m) :
    toll r w h z = localRate r w (raised m w h) z * Real.exp (space z).card := by
  have hw : 0 < w := by linarith [H.lower]
  have he : ((m+1:ℕ):ℝ)*w*(raised m w h - h) = 1/2 := by
    unfold raised
    rw [add_sub_cancel_left]
    field_simp
  unfold toll Sweep.Cluster.charge localRate
  rw [closed_shift _ h (raised m w h),elapsed_eq,he,mul_assoc,mul_assoc,
    ← Real.exp_add,← Real.exp_add]
  congr 2
  unfold cost
  ring

theorem launch_toll (hk : 2 ≤ K) (H : Thin L r w h) (hh : |h| ≤ 1/8)
    (hn : 2048 ≤ n+1) (hd : 1 ≤ d) (hJ : ∀ j ∈ J, room d j) (x : Site L) :
    ∑ z ∈ launches hk n d J (touches {x}), toll r w h z ≤
      24 * Real.exp 2 * (((m+1:ℕ):ℝ)*w*r^2) := by
  let h' := raised m w h
  have H' : Thin L r w h' := { H with center := raised_bound m H.lower hh }
  have hb := bellRate_bounds H.lower H.upper r hn hd
  have hw : 0 < w := by linarith [H.lower]
  calc
    _ ≤ ∑ z ∈ launches hk n d J (touches {x}), localRate r w h' z * Real.exp 2 := by
      refine sum_le_sum fun z hz => ?_
      obtain ⟨j,hj,e,_,u,rfl⟩ := mem_launches.mp hz
      rw [toll_formula H,ring_columns hk H.large e (hJ j hj) u]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (by exact_mod_cast card_le_two (a := src e) (b := dst e))) (H'.nonneg _)
    _ = J.card * ((touches {x}).card * bellRate n d r w) * Real.exp 2 := by
      rw [← sum_mul,launches_sum hk H.large _ hJ]
    _ ≤ ((m+1:ℕ):ℝ) * (12 * (2*w*r^2)) * Real.exp 2 := by
      have h₁ : (J.card:ℝ) ≤ ((m+1:ℕ):ℝ) := by
        exact_mod_cast (card_le_univ J).trans_eq (Fintype.card_fin _)
      have h₂ : ((touches {x}).card:ℝ) ≤ 12 := by
        exact_mod_cast (by simpa using touches_card ({x} : Finset (Site L)) :
          (touches {x}).card ≤ 12)
      have hb' : 0 ≤ bellRate n d r w := (by positivity : 0 ≤ w*r^2/2).trans hb.1
      gcongr
      exact hb.2
    _ = _ := by ring

theorem split_fee (hk : 2 ≤ K) (H : Thin L r w h) (hh : |h| ≤ 1/8)
    (hn : 2048 ≤ n+1) (hd : 1 ≤ d) (hd' : d ≤ m+1)
    (hJ : ∀ j ∈ J, room d j) (h₀ : 0 ∉ J) (x : Site L) :
    fee space (fun z => localRate r w h z * Real.exp (cost z))
        ((particles L K n m).objects univ) x ≤
      24 * Real.exp 2 * (((m+1:ℕ):ℝ)*w*r^2) + Thin.omitted m n d (Jᶜ).card r w := by
  have H' : Thin L r w (raised m w h) :=
    { H with center := raised_bound m H.lower hh }
  rw [fee,← sum_filter]
  refine le_trans ?_ (add_le_add (launch_toll hk H hh hn hd hJ x)
    (show ∑ z ∈ strays hk n d J {x}, toll r w h z ≤ Thin.omitted m n d Jᶜ.card r w from ?_))
  · apply union_bound_fin (toll_nonneg H)
    intro z hz _
    obtain ⟨ho,hx⟩ := mem_filter.mp hz
    exact or_iff_not_imp_left.mpr fun he => mem_filter.mpr
      ⟨ho,⟨x,mem_singleton_self _,mem_space.mp hx⟩,he⟩
  simpa [toll] using! (sum_le_sum (s := strays hk n d J {x}) (fun z _ => raised_charge H z)).trans
    (H'.strays_bound hk {x} hd' h₀)

end Mott.Short
