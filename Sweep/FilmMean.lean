module

public import Sweep.FilmScene

/-! # Normalization and marginals of the joint sample -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Scene
set_option synthInstance.maxSize 512

open Wind Wind.Resolvent Wind.Full Spatial
variable {τ : Type} {L K n m d : ℕ} [NeZero K] [NeZero L] [Fintype τ] {r w ρ : ℝ}
  {B : Book τ L K n m (L^3) d} {cal : Calendar τ m d}
  (hr : 0 ≤ r) (hw : 0 ≤ w) (hp : 0 < ρ) (hu : ρ ≤ 1/2)

variable (cal : Calendar τ m d) (hk : 2 ≤ K) (hl : 3 ≤ L) (hs : L^3 ≤ K)
  {s : ℝ} (U : MeshSize s r w m)


theorem law_eval (f : Scene τ L K n m d → ℝ) :
    (law hr hw hp hu cal hk hl hs n).eval f =
      (bondLaw L K n m hr hw).eval fun z =>
        if he : canonW (L^3) (cubicRates L r) 0 (w/((n+1:ℕ):ℝ)) z ≠ 0 then
          (drawn hp hu (registerFilm cal hk hl hs he)).eval f
        else 0 := by
  rw [law,Weighted.pick_eval]
  refine Weighted.eval_congr _ fun z hz => ?_
  have h₀ : canonW (L^3) (cubicRates L r) 0 (w/((n+1:ℕ):ℝ)) z ≠ 0 := (mem_filter.mp hz).2
  rw [atFilm,dite_eq_left h₀,dite_eq_left h₀]

theorem marginal (f : Film (Site L) K n m × Book.Noise L K n m → ℝ) :
    (law hr hw hp hu cal hk hl hs n).eval (fun a => f (a.book.z,a.seed)) =
      (audience hr hw).eval f := by
  rw [law_eval,audience,Weighted.paired_eval]
  refine Weighted.eval_congr _ fun z hz => ?_
  have h₀ : canonW (L^3) (cubicRates L r) 0 (w/((n+1:ℕ):ℝ)) z ≠ 0 := (mem_filter.mp hz).2
  rw [dite_eq_left h₀,drawn_eval]
  refine Weighted.eval_congr _ fun ξ _ => ?_
  dsimp only
  rw [Weighted.eval_const,pin_total,mul_one]
  rfl

include U in
theorem law_total (n : ℕ) :
    (law hr hw hp hu cal hk hl hs n).total = 1 := by
  have h := marginal hr hw hp hu cal hk hl hs (n := n) (fun _ => 1)
  rw [Weighted.eval_const,Weighted.eval_const,audience_total U hr hw hl,one_mul,one_mul] at h
  exact h

theorem follows {a : Scene τ L K n m d}
    (ha : a ∈ (law hr hw hp hu cal hk hl hs n).dom) : a.book.cal = cal := by
  obtain ⟨z,hz,he⟩ := Weighted.pick_mem _ _ ha
  have h₀ : canonW (L^3) (cubicRates L r) 0 (w/((n+1:ℕ):ℝ)) z ≠ 0 := (mem_filter.mp hz).2
  rw [atFilm,dite_eq_left h₀] at he
  obtain ⟨x,_,rfl⟩ := mem_image.mp he
  rfl

end Mott.Scene
