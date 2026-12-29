module

public import Sweep.OrbitTree
public import Sweep.TicketLoss

/-! # Site weights on the genuine canonical labels -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Mott.Profile
set_option synthInstance.maxSize 512


open BoxGrid Marked Atlas
variable {L p C k a : ℕ} [NeZero L] {u : Occ (Site L) p} {q : Tip (Site L) p}
  {A B : Weighted (Site L)} {x : Site L} {i : Fin p} {R : ℕ} {η θ : ℝ}


def point (A : Weighted (Site L)) (x : Site L) := A.eval (fun y => flag (x = y))

def light (u : Occ (Site L) p) (A : Weighted (Site L)) (i : Fin p) := point A (place u i)

def stock (u : Occ (Site L) p) (A : Weighted (Site L)) := A.eval (fun x => (number u x:ℝ))

def energy (u : Occ (Site L) p) (A : Weighted (Site L)) := A.eval (fun x => (number u x:ℝ)^2)

def test (u : Occ (Site L) p) (C : ℕ) (A : Weighted (Site L)) (i : Fin p) :=
  if stock u A ≤ 2 ∧ number u (place u i) ≤ C then light u A i else 0

def loss (u : Occ (Site L) p) (C : ℕ) (A : Weighted (Site L)) :=
  4*(stock u A - 1)^2 + 2/C * energy u A

omit [NeZero L] in
theorem positive (u : Occ (Site L) p) (A : Weighted (Site L)) (i : Fin p) :
    0 ≤ light u A i := A.eval_nonneg fun _ _ => flag_nonneg _

omit [NeZero L] in
theorem transfer (u : Occ (Site L) p) (A : Weighted (Site L)) (f : Fin p → ℝ) :
    ∑ i, light u A i * f i = A.eval (fun s => ∑ i ∈ seatsAt u s, f i) := by
  simp only [light,point,← Weighted.eval_right]
  rw [← A.eval_sum univ (fun i s => flag (place u i = s) * f i)]
  simp only [seatsAt,flag,ite_mul,one_mul,zero_mul,sum_filter]

omit [NeZero L] in
theorem lights (u : Occ (Site L) p) (A : Weighted (Site L)) :
    ∑ i, light u A i = stock u A := by
  simpa [stock,seats_count] using transfer u A (fun _ => 1)

omit [NeZero L] in
theorem counted (q : Tip (Site L) p) (A : Weighted (Site L)) (k : ℕ) :
    ∑ i, light q.1 A i * flag (Long k q.2 i) = q.localMass k A := by
  simp only [transfer,Tip.localMass,seatsAt,sum_filter]
  rfl

omit [NeZero L] in
theorem test_bounds (u : Occ (Site L) p) (C : ℕ) (A : Weighted (Site L)) (i : Fin p) :
    test u C A i ∈ Set.Icc 0 (light u A i) := by
  unfold test
  split
  · exact ⟨positive _ _ _,le_rfl⟩
  exact ⟨le_rfl,positive _ _ _⟩

omit [NeZero L] in
theorem total (u : Occ (Site L) p) (C : ℕ) (A : Weighted (Site L)) :
    ∑ i, test u C A i ≤ 2 := by
  by_cases h : stock u A ≤ 2
  · exact (sum_le_sum (fun i _ => (test_bounds u C A i).2)).trans ((lights u A).le.trans h)
  simp [test,h]

omit [NeZero L] in
theorem loss_nonneg (u : Occ (Site L) p) (C : ℕ) (A : Weighted (Site L)) :
    0 ≤ loss u C A := by
  have he : 0 ≤ energy u A := A.eval_nonneg fun _ _ => sq_nonneg _
  unfold loss; positivity

end Mott.Profile
