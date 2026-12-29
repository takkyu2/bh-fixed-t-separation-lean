module

public import Sweep.Bridge
public import BH.Equilibrium

/-! # Matching the normalized multiset and occupation bases -/

@[expose] public section
noncomputable section
open Classical Finset Matrix NormedSpace Filter
open scoped Topology

namespace Sweep

variable {L n : ℕ} {v g : ℝ}

namespace Basis

variable {N : ℕ}

theorem site_step (x : BH.Site n) (i : Axis) : Mott.ahead (L := n+3) x i = x + BH.step n i := by
  have he (y : Mott.Site (n+3)) (k : Axis) :
      Mott.ahead y k = fun j => if j = k then y j + 1 else y j := by
    funext j
    by_cases h : j = k
    · subst j
      simp [Mott.ahead, finRotate_apply]
    simp [Mott.ahead, h]
  refine (he x i).trans ?_
  change (fun j => if j = i then x j + 1 else x j) = x + BH.step n i
  ext j
  by_cases h : j = i
  · subst j
    simp [BH.step]
  simp [BH.step, h]

def asOcc (m : BH.Fock n N) : Mott.Occ (BH.Site n) N :=
  ⟨BH.occ m, BH.occupation_sum m⟩

theorem asOcc_pack (x : BH.Labels n N) :
    asOcc (BH.pack x) = Mott.occupation (S := BH.Site n) x := by
  apply Mott.occ_ext
  intro a
  rw [Mott.number_eq]
  exact BH.occ_pack x a

theorem asOcc_injective : Function.Injective (asOcc (n := n) (N := N)) := by
  intro m m' he
  apply Sym.ext
  apply Multiset.ext.mpr
  intro a
  exact congrArg (fun u => Mott.number u a) he

theorem asOcc_surjective : Function.Surjective (asOcc (n := n) (N := N)) := by
  intro u
  obtain ⟨x,hx⟩ := Mott.occupation_surj u
  exact ⟨BH.pack x, (asOcc_pack x).trans hx⟩

def states (n N : ℕ) : BH.Fock n N ≃ Mott.Occ (BH.Site n) N :=
  Equiv.ofBijective asOcc ⟨asOcc_injective, asOcc_surjective⟩

theorem copies (m : BH.Fock n N) :
    BH.copies m = (Mott.labels (asOcc m)).card := by
  rw [BH.copies, Fintype.card_subtype, Mott.labels]
  congr 2
  ext x
  simp only [mem_filter, mem_univ, true_and]
  rw [← asOcc_pack (n := n) x, asOcc_injective.eq_iff]

theorem column (x : BH.Labels n N) (m : BH.Fock n N) :
    BH.B n N x m = Mott.inclusion (BH.Site n) N x (asOcc m) := by
  simp only [BH.B, Mott.inclusion, of_apply, of_apply, ← asOcc_pack (n := n) x,
    asOcc_injective.eq_iff, copies]

theorem raw (a b : BH.Site n) :
    BH.rawHop N a b = Mott.move (S := BH.Site n) N a b := by
  ext x y
  simp only [BH.rawHop, Matrix.sum_apply, Mott.move, of_apply]

theorem hop_entry (a b : BH.Site n) (m k : BH.Fock n N) :
    BH.hop N a b m k = Mott.boson (S := BH.Site n) N a b (asOcc m) (asOcc k) := by
  let B := Mott.inclusion (BH.Site n) N
  let D := Mott.move (S := BH.Site n) N a b
  have aux : Bᵀ * D * B = Mott.boson (S := BH.Site n) N a b := by
    unfold B D
    rw [Matrix.mul_assoc, Mott.move_intertwines, ← Matrix.mul_assoc,
      Mott.inclusion_orthonormal, Matrix.one_mul]
  rw [BH.hop_eq, raw, ← aux]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, column, B, D]

theorem potential (m : BH.Fock n N) :
    Mott.potential (asOcc m) = BH.pairs m := by
  unfold Mott.potential BH.pairs
  rw [Finset.sum_div]
  rfl

theorem trace_exp {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (e : X ≃ Y) (A : Matrix X X ℂ) (D : Matrix Y Y ℂ)
    (he : ∀ x y, A x y = D (e x) (e y)) : trace (exp A) = trace (exp D) := by
  have hp (k : ℕ) (x y : X) : (A^k) x y = (D^k) (e x) (e y) := by
    induction k generalizing x y with
    | zero => simp [Matrix.one_apply]
    | succ k ih =>
      rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply]
      exact Fintype.sum_equiv e _ _ fun z => by rw [ih, he]
  refine Fintype.sum_equiv e _ _ fun x => ?_
  change exp A x x = exp D (e x) (e x)
  rw [← (Mott.matrix_series_entry A x x).tsum_eq,
    ← (Mott.matrix_series_entry D (e x) (e x)).tsum_eq]
  exact tsum_congr fun k => by rw [hp]

end Basis
end Sweep
