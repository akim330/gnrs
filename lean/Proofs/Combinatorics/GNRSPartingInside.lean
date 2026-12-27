import Proofs.Combinatorics.GNRSPartingTrim
import Proofs.Combinatorics.GNRSLiftTail

/-!
# Position of a trimmed cell in the parent

If a child a of the parent A drops its first r rows, it is still a child
of A, and its rows start r rows farther out. The one point to check is
that patterns of the smaller cell miss the parent's columns beyond their
own row. The smaller ring may have other planar rotations than the old
one. The rows beyond the next one are controlled by the old statement.
On the row itself we need that the child's wheel contains the parent's
whole blocks, which is the hypothesis `blocks`.
-/

noncomputable section
open scoped Classical
namespace GNRS.Tiles
open SimpleGraph Disc Column Depth Depth.Surface Round Flat Steiner Set

universe u
variable {V : Type u} [Fintype V] {G E E' F : SimpleGraph V} {N M : List V}
  {S T Y Z C Z' K : Set V} {n₀ d₀ n d r q m s e : ℕ}

namespace Active
variable {a : Active E T Z M n d} {D : Rotation a.P}
  {h : Halo (internal E T) Z a.K (nodes a.L) D (a.U.wheel r).rim}
  {a' : Active E' C Z' M m q} {f : Fin m → Fin n}

/-- The channel is nested in every rotation of its ring. -/
theorem nested (a : Active E T Z M n d) (D : Rotation a.P) :
    Nest (internal E T) Z a.K (nodes a.L) D a.U :=
  a.crossing.nest D a.casing

/-- The part beyond a later row, cut in the old ring, lies beyond the
previous row of the new ring in any rotation of the latter. -/
theorem Cropped.later (t : a.Cropped h a' f) (b : a.Cuts D) (o : Oriented a.U r h)
    (hr : 1 ≤ r) {i : ℕ} (hi : 1 ≤ i) (iq : i+1 ≤ q) (room : r+i+1 < d)
    {g : Halo (internal E T) Z a.K (nodes a.L) D (a.U.wheel (r+i+1)).rim}
    (u : Oriented a.U (r+i+1) g) {D' : Rotation a'.P}
    {l : Halo (internal E' C) Z' a'.K (nodes a'.L) D' (a'.U.wheel i).rim}
    (v : Oriented a'.U i l) : g.core ⊆ l.core := by
  obtain ⟨_,two⟩ := b.layer _ (by omega) room g
  -- The core beyond row r+i+1 is connected and misses all earlier rows.
  have conn : (a.P.induce g.core).Connected := two.1.mono fun _ _ e => by
    rcases (g.sheet_adj a.robust).mp e with k|k
    · exact k.1
    exact k.elim (fun k => g.cycle.edge k) fun k => (g.cycle.edge k).symm
  have off (k) (hk : k < r+i+1) : Disjoint g.core (nodes (a.U.wheel k).rim) :=
    Set.disjoint_right.mpr fun _ m => g.free (u.before k hk) m
  obtain ⟨x,hx⟩ := Disc.inhabited (a.U.wheel (r+i+1)).circuit.connected
  have new := (h.stay_core a.robust conn (off r (by omega)) (g.rim hx)
    (o.behind b.nest hr (by omega) room.le hx)).2
  rw [← t.graph] at new
  refine (l.stay_core a'.robust new ?_ (g.rim hx) ?_).1
  · rw [t.rims i (by omega)]
    exact off _ (by omega)
  refine v.behind (a'.nested D') hi (by omega) iq ?_
  rw [t.rims _ iq]
  exact hx

end Active

/-- A trimmed child is a child. -/
theorem Inside.crop {A : Active G S Y N n₀ d₀} {a : Active E T Z M n d} {g : Fin n → Fin n₀}
    {D₀ : Rotation A.P} {l₀ : Halo (internal G S) Y A.K (nodes A.L) D₀ (A.U.wheel e).rim}
    (w : Inside A a g s e F K l₀) {D : Rotation a.P} (b : a.Cuts D)
    {h : Halo (internal E T) Z a.K (nodes a.L) D (a.U.wheel r).rim} (o : Oriented a.U r h)
    (hr : 1 ≤ r) (room : r+q < d) {a' : Active E' C Z' M m q} {f : Fin m → Fin n}
    (t : a.Cropped h a' f) (cyc : ∃ v, StrictMono (Bend.clock v ∘ g ∘ f)) (sub : C ⊆ T)
    (same : ∀ x ∈ C, ∀ y ∈ C, E'.Adj x y ↔ E.Adj x y)
    (blocks : ∀ i < d, ∀ j,
      nodes ((A.U.wheel (s+i)).block (g j)) ⊆ nodes (a.U.wheel i).rim) :
    Inside A a' (g ∘ f) (s+r) e F K l₀ ∧
      ∀ i < q, ∀ j, nodes ((A.U.wheel (s+r+i)).block (g (f j))) ⊆ nodes (a'.U.wheel i).rim := by
  have wide := w.room
  have fresh : ∀ i < q, ∀ j,
      nodes ((A.U.wheel (s+r+i)).block (g (f j))) ⊆ nodes (a'.U.wheel i).rim := by
    intro i hi j
    rw [t.rims i hi.le,Nat.add_assoc]
    exact blocks (r+i) (by omega) (f j)
  refine ⟨⟨by omega,sub.trans w.sub,?_,cyc,?_,?_,?_,?_,w.gates,?_,?_⟩,fresh⟩
  · intro x y e
    exact w.edges ⟨(same x e.2.1 y e.2.2).mp e.1,sub e.2.1,sub e.2.2⟩
  · intro i hi j
    rw [t.start,w.start _ (by omega),Nat.add_assoc]
    rfl
  · intro i hi j
    rw [t.stop,w.stop _ (by omega),Nat.add_assoc]
    rfl
  · intro i hi j
    rw [t.mid,w.mid _ (by omega),Nat.add_assoc]
    rfl
  · exact (Set.union_subset_union_left _ sub).trans w.under
  · exact fun j => (private_mono A.U (by omega) _).trans (w.columns (f j))
  intro i hi iq D' l v j
  refine Set.disjoint_left.mpr fun x hx ⟨hC,out⟩ => out ?_
  -- Split the parent's column at the row following row i.
  have split : x ∈ A.U.sectionAt (s+(r+i)) (g (f j)) ∨
      x ∈ A.U.privatePath (s+(r+i+1)) e (g (f j)) := by
    rcases hx with rfl|⟨k,lo,up,m⟩
    · exact .inr (.inl rfl)
    rcases lo.eq_or_lt with rfl|lt
    · exact .inl (by rwa [Nat.add_assoc] at m)
    exact .inr (.inr ⟨k,by omega,up,m⟩)
  rcases split with (m|m)|m
  · refine l.rim (fresh i iq j ?_)
    rwa [Nat.add_assoc]
  · refine v.mid_core (a'.nested D') hi le_rfl iq j ?_
    rwa [t.mid,w.mid _ (by omega)]
  obtain ⟨k,u⟩ := b.nest.orient (r+i+1) (by omega) (by omega)
  refine t.later b o hr hi iq (by omega) u v ?_
  by_contra no
  exact Set.disjoint_left.mp (w.tail (r+i+1) (by omega) (by omega) D k u (f j)) m ⟨sub hC,no⟩

#print axioms Active.nested
#print axioms Active.Cropped.later
#print axioms Inside.crop
end GNRS.Tiles
