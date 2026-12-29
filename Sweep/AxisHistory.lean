module

public import Sweep.AxisSwap

/-! # An axis transposition acts bijectively on full histories with unchanged mass -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology

namespace Sweep.AxisSwap
set_option synthInstance.maxSize 512


variable (i j : Axis)
local notation "τ" => Equiv.swap i j


variable {L n : ℕ}

def word (w : Word L n) : Word L n := event i j ∘ w
def history (h : History L n) : History L n := (h.1,config i j h.2.1,word i j h.2.2)

theorem history_inv : Function.Involutive (history i j (L:=L) (n:=n)) := by
  rintro ⟨σ,x,w⟩
  have hw : word i j (word i j w) = w := funext fun a => event_inv i j (w a)
  simp only [history,config_inv i j x,hw]

def perm (L n : ℕ) : Equiv.Perm (History L n) :=
  Function.Involutive.toPerm _ (history_inv i j)

theorem endpoint (x : Config L) (l : List (Event L)) :
    (l.map (event i j)).foldl advance (config i j x) =
      config i j (l.foldl advance x) := by
  induction l generalizing x with
  | nil => rfl
  | cons e l ih => rw [List.map_cons,List.foldl_cons,List.foldl_cons,advance_eq,ih]

theorem product (v g : ℝ) (x : Config L) (l : List (Event L)) :
    (l.map (event i j)).foldr (fun e f y => rate v g y e * f (advance y e))
        (fun _ => (1 : ℝ)) (config i j x) =
      l.foldr (fun e f y => rate v g y e * f (advance y e)) (fun _ => (1 : ℝ)) x := by
  induction l generalizing x with
  | nil => rfl
  | cons e l ih => rw [List.map_cons,List.foldr_cons,List.foldr_cons,advance_eq,rate_eq,ih]

theorem list_eq (w : Word L n) : List.ofFn (word i j w) = (List.ofFn w).map (event i j) := by
  rw [List.map_ofFn]
  rfl

theorem mass_eq (v g : ℝ) (h : History L n) : mass v g (perm i j L n h) = mass v g h := by
  obtain ⟨σ,x,w⟩ := h
  rw [show perm i j L n (σ,x,w) = (σ,config i j x,word i j w) from rfl]
  simp only [mass,weight,list_eq,endpoint,product,
    show config i j x ∘ σ = config i j (x ∘ σ) from rfl,(config_inv i j).injective.eq_iff]

theorem sign_eq (e : Edge L) : signStep (edge i j e) j = signStep e i := by
  have h : τ e.2.1 = j ↔ e.2.1 = i := by
    simpa only [Equiv.swap_apply_left] using (show τ e.2.1 = τ i ↔ e.2.1 = i from (Equiv.swap i j).injective.eq_iff)
  simp only [edge,signStep,h]
  rfl

theorem crossing_eq (e : Event L) : crossing (event i j e) j = crossing e i := by
  rcases e with _ | ⟨e,a⟩
  · rfl
  · have h : (edge i j e).1 j = e.1 i := by simp [edge,site]
    simp [event,crossing,h,sign_eq]

theorem winding_eq (w : Word L n) (C : Finset (Label L)) :
    WC (word i j w) j C = WC w i C := by
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  simp only [word,Function.comp_apply,crossing_eq]
  cases w b <;> rfl

theorem isotropic (v g : ℝ) (L : ℕ) : I v g j L = I v g i L := by
  refine tsum_congr fun n => ?_
  rw [← Equiv.sum_comp (perm i j L n)]
  refine sum_congr rfl fun h _ => ?_
  rw [mass_eq]
  change mass v g h * (∑ C ∈ cycles h.1, (WC (word i j h.2.2) j C : ℝ)^2) = _
  simp only [winding_eq]

end Sweep.AxisSwap
