module

public import Sweep.GeoTerms

/-! # Time indices on a simple path and its neighboring sites -/

@[expose] public section
noncomputable section
open Classical Finset Equiv Matrix Filter
open scoped Topology
namespace Sweep.Geo
set_option synthInstance.maxSize 512

variable {S : Type} {A : S → Finset S} {f : ℕ → S} {u : S} {i j k n : ℕ}

structure Network (A : S → Finset S) : Prop where
  simple : ∀ x, x ∉ A x
  symm : ∀ {x y}, y ∈ A x → x ∈ A y
  six : ∀ x, (A x).card ≤ 6
  triangle : ∀ {x y u}, y ∈ A x → x ∈ A u → y ∉ A u
  square : ∀ {x y z u v}, x ≠ z → x ∈ A y → z ∈ A y →
    x ∈ A u → z ∈ A u → x ∈ A v → z ∈ A v → u ≠ y → v ≠ y → u = v

structure Route (A : S → Finset S) (f : ℕ → S) (n : ℕ) : Prop where
  moves : ∀ i < n, f (i+1) ∈ A (f i)
  inj : ∀ i ≤ n, ∀ j ≤ n, f i = f j → i = j

def past (f : ℕ → S) (j : ℕ) := (List.range j).reverse.map f

theorem past_succ (f : ℕ → S) (j : ℕ) : past f (j+1) = f j :: past f j := by
  simp [past,List.range_succ]

theorem past_mem : u ∈ past f j ↔ ∃ i < j, f i = u := by simp [past]

theorem past_at (h : i < j) : (past f j)[i]? = some (f (j-1-i)) := by
  rw [past,List.getElem?_map,List.getElem?_reverse (by simpa using h),List.length_range,
    List.getElem?_range (by omega)]
  rfl

theorem past_sees (hk : 0 < k) :
    sees A u (past f j) k ↔ k ≤ j ∧ f (j-k) ∈ A u := by
  unfold sees
  by_cases hj : k ≤ j
  · rw [past_at (by omega : k-1 < j),show j-1-(k-1) = j-k by omega]
    simp [hj]
  rw [List.getElem?_eq_none (by simp [past]; omega)]
  simp [hj]

theorem past_clear (h : k ≤ j) (he : f j ≠ u) :
    u ∉ (past f j).take k ↔ clear f u (j-k) k := by
  rw [List.mem_take_iff_getElem]
  have hl : (past f j).length = j := by simp [past]
  constructor
  · intro hn t ht ht' heq
    by_cases eq : t = j
    · exact he (eq ▸ heq)
    have hh : j-1-t < j := by omega
    have he' := past_at (f := f) hh
    rw [show j-1-(j-1-t) = t by omega,heq] at he'
    exact hn ⟨j-1-t,by omega,(List.getElem?_eq_some_iff.mp he').choose_spec⟩
  intro hc
  rintro ⟨t,ht,heq⟩
  have ht' : t < j := by omega
  have he' := past_at (f := f) ht'
  rw [List.getElem?_eq_getElem (by omega),heq] at he'
  exact hc (j-1-t) (by omega) (by omega) (Option.some.inj he'.symm)

def contacts (A : S → Finset S) (f : ℕ → S) (n : ℕ) (u : S) :=
  (range (n+1)).filter fun i => f i ∈ A u

theorem in_contacts : i ∈ contacts A f n u ↔ i ≤ n ∧ f i ∈ A u := by
  simp [contacts]

variable [DecidableEq S]

def track (f : ℕ → S) (n : ℕ) := (range (n+1)).image f

theorem in_track : u ∈ track f n ↔ ∃ i ≤ n, f i = u := by
  simp [track]

omit [DecidableEq S] in
theorem contacts_bound (hA : Network A) (h : Route A f n) (u : S) :
    (contacts A f n u).card ≤ 6 := by
  refine le_trans (card_le_card_of_injOn f
    (fun i hi => (in_contacts.mp hi).2) ?_) (hA.six u)
  exact fun i hi j hj => h.inj i (in_contacts.mp hi).1 j (in_contacts.mp hj).1

theorem external_links (h : u ∉ track f n) (A : S → Finset S) (k : ℕ) :
    links f u (contacts A f n u) k = ((contacts A f n u).filter fun i =>
      i+k ∈ contacts A f n u) := by
  ext i
  simp only [links,mem_filter,and_congr_right_iff]
  intro _
  refine ⟨And.left,fun hi => ⟨hi,?_⟩⟩
  intro j _ hj he
  exact h (in_track.mpr ⟨j,hj.trans (in_contacts.mp hi).1,he⟩)

end Sweep.Geo
