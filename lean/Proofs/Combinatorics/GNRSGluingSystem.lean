import Proofs.Combinatorics.GNRSGluingCollar

/-!
# The system after cutting at a row and after gluing one strip

First the whole disk outside one row is given to the surface. Then a
strip is glued to the new rim, and what remains of the cell becomes one
new cell. No vertex is deleted in these two steps.
-/

noncomputable section
open scoped Classical
namespace GNRS.Tiles
open SimpleGraph Disc Column Depth Depth.Surface Depth.Surface.System Round Flat Steiner Function

universe u
variable {V : Type u} {q m e n t : ℕ} {i : Fin q} {S T Z : Set V}
  {G P : SimpleGraph V} {f : Fin q → List V} {cell : Fin q → Set V}
  {net : Fin q → SimpleGraph V}

/-- Replacing an entry twice is the same as replacing it once. -/
theorem revise_update {α : Type u} (p : Fin q → α) (x : α) (g : Fin n → α) :
    revise {i} (update p i x) g = revise {i} p g := by
  funext k
  obtain ⟨j|j,rfl⟩ := (index {i} n).surjective k
  · rw [System.old,System.old,update_of_ne]
    exact fun h => j.2 h
  rw [System.add,System.add]

section Slide
variable [Fintype V] {A : Surface S (Set.range f) m} {n d r : ℕ} {K W : Set V}
  {H : SimpleGraph V} {a : Active (net i) (cell i) Z (f i) n d} {D : Rotation a.P}

/-- The compressed cell is cut at row r. -/
theorem slide_row (u : a.Cuts D) (tr : Shrink (net i) (cell i) W K)
    (ok : Narrow G (net i) (cell i) Z) (hr : 0 < r) (rd : r < d)
    (l : Halo (internal (net i) (cell i)) Z a.K (nodes a.L) D (a.U.wheel r).rim)
    (core : l.core ⊆ K) (b : Base t G S Z A cell net i W K H) :
    ∃ B : Surface (S ∪ l.core) (Set.range (update f i (a.U.wheel r).rim)) m,
      Surface.System H (Z ∪ W) B (update cell i (K ∩ l.society))
        (update net i (inner l.rest (cell i) W K l.society)) ∧
      Faithful H (Z ∪ W) (update cell i (K ∩ l.society))
        (update net i (inner l.rest (cell i) W K l.society)) ∧
      Supported H (unionCells (S ∪ l.core) (update cell i (K ∩ l.society)) ∪ (Z ∪ W)) ∧
      ∀ x y, B.Edge x y ↔ A.Edge x y ∨ (l.sheet a.robust).graph.Adj x y := by
  have c := u.pressed_collar tr ok hr rd l core
  have c' : Collar (update net i (pressed (net i) (cell i) W K) i) (update cell i K i) (f i)
      (l.sheet a.robust).graph l.core (a.U.wheel r).rim
      (inner l.rest (cell i) W K l.society) (K ∩ l.society) := by
    rwa [update_self,update_self]
  obtain ⟨B,s,o,-,edges⟩ := b.sys.slide_genuine b.faith b.no c' (by
    intro x hx y hy e
    have := b.faith i x (by rw [update_self]; exact hx.1) y (by rw [update_self]; exact hy.1)
      (by rw [update_self]; exact a.inner_le l e)
    exact this)
  have ar := c'.area S
  simp only [update_idem] at s o ar
  exact ⟨B,s,o,by rw [ar]; exact b.supp,edges⟩

end Slide

section Strip
variable {D : Surface S (Set.range f) m}

/-- One strip T in cell i. The remaining cell keeps all vertices off T
and the new rims g. -/
theorem strip_advance (h : Surface.System G Z D cell net) {g : Fin n → List V}
    (C : Surface (S ∪ T) (Set.range (revise {i} f g)) e)
    (edges : ∀ x y, C.Edge x y ↔ D.Edge x y ∨ P.Adj x y)
    (sub : T ⊆ cell i) (stay : nodes (f i) \ T ⊆ exposed (Set.range g))
    (next : exposed (Set.range g) ⊆ nodes (f i) ∪ T)
    (inside : ∀ x ∈ T, ∀ y ∈ T, (net i).Adj x y → P.Adj x y)
    (exit : ∀ x ∈ T, ∀ y ∈ cell i \ T, (net i).Adj x y → x ∈ exposed (Set.range g)) :
    Advance D (cell i) (net i) C (survivors (cell i) T (Set.range g)) ∅
      (residual (net i) (cell i) T ∅ (Set.range g)) ∧
    Window (S ∪ T) (survivors (cell i) T (Set.range g)) (Set.range g) (others f i) := by
  have w := h.window i
  have mar : Margin (cell i) T {f i} (Set.range g) :=
    ⟨sub,by rwa [exposed_one],by rwa [exposed_one]⟩
  have fit : BanksFit (cell i) T ∅ (exposed (Set.range g)) (net i) P :=
    ⟨Set.empty_subset _,by simpa using inside,by simpa using exit⟩
  refine ⟨⟨Set.subset_union_left,Set.union_subset_union Set.Subset.rfl sub,
    mar.sub_res w,Set.empty_subset _,?_,fun x y e => (edges x y).mpr (.inl e),?_⟩,mar.window w⟩
  · intro x hx
    by_cases a : x ∈ T
    · exact .inl (.inl (.inr a))
    exact .inl (.inr (.inl ⟨hx,a⟩))
  intro x hx y hy adj
  by_cases both : x ∈ T ∧ y ∈ T
  · exact .inl ((edges x y).mpr (.inr (inside x both.1 y both.2 adj)))
  have rx := fit.retain (R' := Set.range g) Set.Subset.rfl hx hy adj both
  have ry := fit.retain (R' := Set.range g) Set.Subset.rfl hy hx adj.symm fun h => both h.symm
  exact .inr ⟨rx,ry,adj,⟨rx,hx.2⟩,⟨ry,hy.2⟩⟩

/-- The new system when the strip leaves only one opening. -/
theorem strip_system [Finite V] (h : Surface.System G Z D cell net) (ok : Faithful G Z cell net)
    (no : NoBiclique G Z t) (sup : Supported G (unionCells S cell ∪ Z)) {M : List V}
    (C : Surface (S ∪ T) (Set.range (revise {i} f (fun _ : Fin 1 => M))) e)
    (ord : Perimeters (revise {i} f (fun _ : Fin 1 => M)))
    (edges : ∀ x y, C.Edge x y ↔ D.Edge x y ∨ P.Adj x y)
    (sub : T ⊆ cell i) (stay : nodes (f i) \ T ⊆ nodes M) (next : nodes M ⊆ nodes (f i) ∪ T)
    (inside : ∀ x ∈ T, ∀ y ∈ T, (net i).Adj x y → P.Adj x y)
    (exit : ∀ x ∈ T, ∀ y ∈ cell i \ T, (net i).Adj x y → x ∈ nodes M) :
    let J := survivors (cell i) T {M}
    ∃ C' : Surface (S ∪ T) (Set.range (revise {i} f (fun _ : Fin 1 => M))) e,
      Surface.System G Z C' (revise {i} cell (fun _ : Fin 1 => J))
        (revise {i} net (fun _ : Fin 1 => internal (net i) J)) ∧
      Faithful G Z (revise {i} cell (fun _ : Fin 1 => J))
        (revise {i} net (fun _ : Fin 1 => internal (net i) J)) ∧
      Supported G (unionCells (S ∪ T) (revise {i} cell (fun _ : Fin 1 => J)) ∪ Z) ∧
      ∀ x y, C'.Edge x y ↔ C.Edge x y := by
  intro J
  have one : Set.range (fun _ : Fin 1 => M) = {M} := Assignment.range_one M
  obtain ⟨adv,win⟩ := strip_advance h C edges sub (by rwa [one,exposed_one])
    (by rwa [one,exposed_one]) inside (by rwa [one,exposed_one])
  rw [one] at adv win
  have nd : M.Nodup := by simpa [System.add] using ord.nd (index {i} 1 (.inr 0))
  have long : 3 ≤ M.length := by simpa [System.add] using ord.long (index {i} 1 (.inr 0))
  have part := Assignment.single (residual (net i) (cell i) T ∅ {M}) win nd long
  have same : Set.range (revise {i} f (fun _ : Fin 1 => M)) =
      Set.range (fun _ : Fin 1 => M) ∪ others f i := by rw [range_eq]; rfl
  let C₀ := C.reindex same
  have adv' : Advance D (cell i) (net i) C₀ J ∅ (residual (net i) (cell i) T ∅ {M}) :=
    ⟨adv.old,adv.support,adv.sub,adv.paid,adv.cover,adv.kept,adv.edges⟩
  have real : Narrow (net i) (residual (net i) (cell i) T ∅ {M}) J ∅ := narrow_residual
  obtain ⟨C',s,o,-,ed⟩ := h.rejoin ok adv' real part rfl no
  have gr : Assignment.graph (residual (net i) (cell i) T ∅ {M}) ∅ (fun _ : Fin 1 => J) =
      fun _ : Fin 1 => internal (net i) J := by
    funext j
    ext x y
    constructor
    · rintro ⟨⟨a,b,c⟩,-,-⟩
      exact ⟨a,b.1,c.1⟩
    rintro ⟨a,b,c⟩
    exact ⟨⟨a,⟨b,id⟩,⟨c,id⟩⟩,⟨b,id⟩,⟨c,id⟩⟩
  simp only [Set.union_empty] at s o
  rw [gr] at s o
  refine ⟨C',s,o,?_,ed⟩
  intro x y e
  rcases sup e with (v | ⟨j,v⟩) | v
  · exact .inl (.inl (.inl v))
  · by_cases eq : j = i
    · subst eq
      by_cases xt : x ∈ T
      · exact .inl (.inl (.inr xt))
      refine .inl (.inr ⟨index {j} 1 (.inr 0),?_⟩)
      rw [System.add]
      exact .inl ⟨v,xt⟩
    refine .inl (.inr ⟨index {i} 1 (.inl ⟨j,eq⟩),?_⟩)
    rw [System.old]
    exact v
  exact .inr v

end Strip

#print axioms revise_update
#print axioms slide_row
#print axioms strip_advance
#print axioms strip_system
end GNRS.Tiles
