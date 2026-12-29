module

public import Winding.BoxMass

/-! # A uniformly rooted cycle sees a dense box -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott.Wind
set_option synthInstance.maxSize 512

open BoxGrid Atlas

variable {L H l p g u z m : ℕ} [NeZero L] [NeZero p]
  {ℓ : Layout H} {ζ γ s r w : ℝ}


def uniformBox {S ι : Type} [Fintype S] [Fintype ι] (ζ : ℝ) (A : ι → Weighted S)
    (q : Tip S p) := (unif (Fin p)).eval fun a => oneBox ζ A a q

theorem orbit_box {S ι : Type} [Fintype S] [Fintype ι] (ζ : ℝ) (A : ι → Weighted S)
    (q : Tip S p) {a b : Fin p} (h : q.2.SameCycle a b) :
    oneBox ζ A a q = oneBox ζ A b q := by
  have he : touched {a} q = touched {b} q := by
    funext x
    simp only [touched,Live,mem_singleton,exists_eq_left]
    rw [show q.2.SameCycle a (resident q.1 x) ↔ q.2.SameCycle b (resident q.1 x)
      from ⟨fun e => h.symm.trans e,fun e => h.trans e⟩]
  rw [oneBox,oneBox,he]

theorem uniform_lower {S ι : Type} [Fintype S] [Fintype ι] (ξ ζ : ℝ) (A : ι → Weighted S)
    (a : Fin p) (q : Tip S p) :
    2*ξ*markedBox ξ ζ A a q ≤ uniformBox ζ A q := by
  have hn (b : Fin p) : 0 ≤ oneBox ζ A b q := Weighted.event_nonneg _ _
  rw [markedBox]
  split
  next h =>
    rw [uniformBox,unif_eval,Fintype.card_fin,le_div_iff₀ (Nat.cast_pos.mpr (NeZero.pos _)),
      mul_right_comm]
    refine (mul_le_mul_of_nonneg_right h.le (hn a)).trans ?_
    rw [← nsmul_eq_mul,← sum_const]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ (orbit q.2 a))
      (f := fun b => oneBox ζ A b q) (fun b _ _ => hn b))
    exact le_of_eq (sum_congr rfl fun b hb => orbit_box ζ A q (mem_filter.mp hb).2)
  rw [mul_zero]
  exact Weighted.eval_nonneg _ fun _ _ => hn _

def AverageBox (L m : ℕ) (r w γ ζ : ℝ) [NeZero L] (ℓ : Layout H) (l : ℕ) :=
  ∀ᶠ n : ℕ in atTop, ∀ v : ℝ,
    ∀ P : MeshLaw (L^3) ((n+1)*(m+1)) (cubicRates L r) v (w / ((n+1:ℕ):ℝ)),
    P.Projected (L^3) (price L) → γ ≤ P.law.eval (uniformBox ζ (ℓ.area L l))

omit [NeZero p] in
theorem LargeBox.uniform (h : LargeBox L m r w γ ζ ℓ l) (hz : ℓ.zoned L)
    (hl : l ≤ ℓ.d) (hp : ((L^3:ℕ):ℝ) ≤ coverCost ℓ.b * ℓ.space)
    (hγ : 0 < γ) (hζ : ζ < 1) :
    AverageBox L m r w (densityGain ℓ γ ζ / 4 * γ) ζ ℓ l := by
  filter_upwards [h.mark hz hl hp hγ hζ] with n hn
  intro v P hP
  obtain ⟨a,ha⟩ := hn v P hP
  have hg := densityGain_pos ℓ hγ hζ
  have ht := P.law.eval_mono fun q _ =>
    uniform_lower (densityGain ℓ γ ζ / 4) ζ (ℓ.area L l) a q
  rw [Weighted.eval_mul] at ht
  refine (le_of_eq ?_).trans ((mul_le_mul_of_nonneg_left ha (by positivity)).trans ht)
  ring

end Mott.Wind

