import Proofs.Combinatorics.GNRSGluingInside

/-!
# A ring around a strip inside a compressed cell

The parent's cell is compressed twice. The child is a ring which reuses
q rows of the first child on some columns and then goes around a second
strip. After its last common row, the rest of a column up to row β is
connected in the new ring off all earlier rows. After row β the column
does not return to the child, except for the gate at which this part ends.
So the ring is a child of the parent in the graph compressed twice.

Two points need care. The child's graph may lack edges of the first
child, so the later part of a column must be connected by itself and not
only together with earlier rows. And the parent's blocks on rows between
r+q and β need not be the blocks of the first child. A vertex of the new
cell on the parent's block must lie on the first child's column.
-/

noncomputable section
open scoped Classical
namespace GNRS.Tiles
open SimpleGraph Disc Column Depth Depth.Surface Round Flat Steiner Bend

universe u
variable {V : Type u} [Fintype V] {G E E' F : SimpleGraph V} {N M M' : List V}
  {S T Y Z C Z' K W' K' : Set V} {n₀ d₀ n d r β q m s e : ℕ}
  {A : Active G S Y N n₀ d₀} {a : Active E T Z M n d} {g : Fin n → Fin n₀} {D₀ : Rotation A.P}
  {l₀ : Halo (internal G S) Y A.K (nodes A.L) D₀ (A.U.wheel e).rim}

/-- A child inside a cell which is compressed twice. The sets `far` are
those of `Inside.of_outer`, for the columns of the parent. -/
theorem Inside.wrap_of_outer (w : Inside A a g s e F K l₀) (low : r+q < d)
    (drop : K \ K' ⊆ T) {a' : Active E' C Z' M' m q} {f : Fin m → Fin n}
    (cyc : ∃ v, StrictMono (Bend.clock v ∘ g ∘ f))
    (start : ∀ i < q, ∀ j, a'.U.start i j = a.U.start (r+i) (f j))
    (stop : ∀ i < q, ∀ j, a'.U.stop i j = a.U.stop (r+i) (f j))
    (mid : ∀ i < q, ∀ j, a'.U.mid i j = a.U.mid (r+i) (f j))
    (sub : C ⊆ T ∩ K') (edges : internal E' C ≤ pressed F K W' K')
    (gates : Set.range (A.U.stop (e-1)) ⊆ K')
    (columns : ∀ j, A.U.privatePath (s+r+1) e (g (f j)) ⊆ K')
    (blocks : ∀ i < q, ∀ j,
      nodes ((A.U.wheel (s+r+i)).block (g (f j))) ⊆ nodes (a'.U.wheel i).rim)
    (far : ∀ j, ∃ B : Set V, (a'.P.induce B).Connected ∧
      C ∩ A.U.privatePath (s+r+q) e (g (f j)) ⊆ B ∧ a'.U.stop (q-1) j ∈ B ∧
      ∀ i, 1 ≤ i → i < q → Disjoint B (nodes (a'.U.wheel i).rim)) :
    Inside A a' (g ∘ f) (s+r) e (pressed F K W' K') K' l₀ := by
  have room := w.room
  have mid' : ∀ i < q, ∀ j, a'.U.mid i j = A.U.mid (s+r+i) ((g ∘ f) j) := by
    intro i hi j
    rw [mid i hi,w.mid _ (by omega),Nat.add_assoc]
    rfl
  refine ⟨by omega,sub.trans Set.inter_subset_right,edges,cyc,?_,?_,mid',?_,gates,columns,?_⟩
  · intro i hi j
    rw [start i hi,w.start _ (by omega),Nat.add_assoc]
    rfl
  · intro i hi j
    rw [stop i hi,w.stop _ (by omega),Nat.add_assoc]
    rfl
  · rintro x (m|⟨hS,no⟩)
    · exact w.under (.inl (sub m).1)
    by_cases k : x ∈ K
    · exact w.under (.inl (drop ⟨k,no⟩))
    exact w.under (.inr ⟨hS,k⟩)
  exact fun i hi iq _ _ v => a'.tail_core (U := A.U) (f := g ∘ f) mid' blocks far hi iq v

/-- A child whose ring goes around a strip, inside a compressed cell. The
part of a column from row r+q to row β is connected in the new ring. -/
theorem Inside.wrap_of_conn (w : Inside A a g s e F K l₀) (pos : 0 < q)
    (low : r+q < β) (high : β < d) (drop : K \ K' ⊆ T)
    {a' : Active E' C Z' M' m q} {f : Fin m → Fin n}
    (cyc : ∃ v, StrictMono (Bend.clock v ∘ g ∘ f))
    (start : ∀ i < q, ∀ j, a'.U.start i j = a.U.start (r+i) (f j))
    (stop : ∀ i < q, ∀ j, a'.U.stop i j = a.U.stop (r+i) (f j))
    (mid : ∀ i < q, ∀ j, a'.U.mid i j = a.U.mid (r+i) (f j))
    (sub : C ⊆ T ∩ K') (edges : internal E' C ≤ pressed F K W' K')
    (gates : Set.range (A.U.stop (e-1)) ⊆ K')
    (columns : ∀ j, A.U.privatePath (s+r+1) e (g (f j)) ⊆ K')
    (blocks : ∀ i < q, ∀ j,
      nodes ((A.U.wheel (s+r+i)).block (g (f j))) ⊆ nodes (a'.U.wheel i).rim)
    (conn : ∀ j, (a'.P.induce (a.U.privatePath (r+q) β (f j))).Connected)
    (off : ∀ i, 1 ≤ i → i < q → ∀ j,
      Disjoint (a.U.privatePath (r+q) β (f j)) (nodes (a'.U.wheel i).rim))
    -- between rows r+q and β the parent's column meets the child only here
    (back : ∀ j, C ∩ A.U.privatePath (s+r+q) (s+β) (g (f j)) ⊆ a.U.privatePath (r+q) β (f j))
    (far : ∀ j, Disjoint (A.U.privatePath (s+β) e (g (f j)) \ {a.U.stop (β-1) (f j)}) C) :
    Inside A a' (g ∘ f) (s+r) e (pressed F K W' K') K' l₀ := by
  refine w.wrap_of_outer (by omega) drop cyc start stop mid sub edges gates columns blocks
    fun j => ⟨_,conn j,?_,?_,fun i hi iq => off i hi iq j⟩
  · rintro x ⟨hC,hx⟩
    by_cases eq : x = a.U.stop (β-1) (f j)
    · exact .inl eq
    rcases hx with rfl|⟨t,lo,up,h⟩
    · exact (Set.disjoint_left.mp (far j) ⟨.inl rfl,eq⟩ hC).elim
    by_cases tb : t < s+β
    · exact back j ⟨hC,.inr ⟨t,lo,tb,h⟩⟩
    exact (Set.disjoint_left.mp (far j) ⟨.inr ⟨t,by omega,up,h⟩,eq⟩ hC).elim
  rw [stop _ (by omega),show r+(q-1) = r+q-1 by omega]
  exact .inr ⟨r+q,le_rfl,low,.inl (a.U.stop_block (by omega) (by omega) _)⟩

#print axioms Inside.wrap_of_outer
#print axioms Inside.wrap_of_conn
end GNRS.Tiles
