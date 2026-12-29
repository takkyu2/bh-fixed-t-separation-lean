module

public import Sweep.TagLoads

/-! # The canonical cycle numerator as a marked bag average -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Mott.Tags
set_option synthInstance.maxSize 512

open Sweep.Loops
variable {S : Type} [Fintype S] [DecidableEq S] {k p n m N K : ℕ}
    {B : Matrix S S ℝ} {t h w : ℝ}

variable [NeZero K] {G : Vicinity S}

def tagged (k : ℕ) (B : Matrix S S ℝ) (t : ℝ) (A : Finset (Film S K n m)) :=
  cut (run (run (tag k B t)) (loads A)) (turn S k)

theorem cycle_gas (hn : Fintype.card S = k+p)
    (hs : Supported G B) (hd : ∀ x, B x x = 0) (h t : ℝ) :
    (∑ z : Film S K n m, pinned (period K n m B h t) p z *
       cut (excursion k B t z) (turn S k)) =
      (catalog G K n m).massOn (closedW B h t) univ
        (fun A => flag (Catalogue.charge excess A = -(k:ℤ)) * tagged k B t A) := by
  have he := film_gas (h := h) (t := t) hs hd univ
    (fun (A : Finset (Film S K n m)) j => flag (j = -(k:ℤ)) * tagged k B t A)
  simp only [subset_univ,ite_true] at he
  unfold Catalogue.charge
  rw [← he]
  refine sum_congr rfl fun z _ => ?_
  rw [pinned_charge hn,mul_assoc]
  by_cases hz : closedW B h t z = 0
  · simp [hz]
  rw [tagged,loads_pieces (film_routed hs hz)]
  rfl

def share (H : LabelKernel S N) (k : ℕ) :=
  observable H k / symTrace H / N

theorem share_marked (hn : N = Fintype.card S) (hk : k+1 ≤ N) (hp : N ≤ K)
    (hs : Supported G B) (hd : ∀ x, B x x = 0) (h w : ℝ) (n m : ℕ) :
    share (mesh N (m+1) (n+1) h w B) (k+1) =
      field (k+1) ((m+1:ℕ)*w) h *
      (catalog G K n m).marked (closedW B h (w / (n+1:ℕ))) excess (-((k+1:ℕ):ℤ))
        (tagged (k+1) B (w / (n+1:ℕ))) / N := by
  subst N
  let p := Fintype.card S - (k+1)
  have hsplit : Fintype.card S = k+1+p := by unfold p; omega
  rw [share,mesh_cycle hsplit (show p ≤ K by omega),cycle_gas hsplit hs hd,
    Catalogue.marked,← sector_coeff hs hd,sector_board,boardSum_eq,
    filmSum_glue hp,mul_div_assoc]

end Mott.Tags

