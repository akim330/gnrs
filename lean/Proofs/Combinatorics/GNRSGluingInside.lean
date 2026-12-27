import Proofs.Combinatorics.GNRSPartingDeep

/-!
# A new ring made from the rows of the parent

After gluing a strip, the new protected ring reuses rows c to c+δ of the
parent on some of its columns. The ring itself may leave the parent's
rows beyond its last row. We check that it is a child of the parent.

The new ring can have several planar rotations. A cut at row r of the
child is therefore controlled as follows, whatever the rotation is. On
the common rows the parent's columns lie on the child's own rows and
columns. Farther out, the part of a parent's column which returns to the
new society must be joined to the child's last row by a connected set of
the ring that avoids the earlier rows. Such a set cannot pass the cut.
The last row, the bare rim and a path between them form a set of this
kind, so the condition can be met by adding pieces attached to them.
-/

noncomputable section
open scoped Classical
namespace GNRS.Tiles
open SimpleGraph Disc Column Depth Depth.Surface Round Flat Steiner Bend

universe u
variable {V : Type u} [Fintype V] {E E' F P : SimpleGraph V} {M M' : List V}
  {T T' Z Z' K : Set V} {n d c e m δ : ℕ}

namespace Active

/-- The columns between two rows lie beyond the first of them. -/
theorem private_core (a : Active E T Z M n d) {D : Rotation a.P} {r s : ℕ}
    {h : Halo (internal E T) Z a.K (nodes a.L) D (a.U.wheel r).rim} (o : Oriented a.U r h)
    (hr : 1 ≤ r) {b : ℕ} (rb : r ≤ b) (bs : b < s) (sd : s ≤ d) (j : Fin n) :
    a.U.privatePath b s j ⊆ h.core := by
  rintro x (rfl|⟨i,bi,is,m|m⟩)
  · exact o.behind (a.nested D) hr (by omega) sd (a.U.stop_rim (by omega) sd j)
  · exact o.behind (a.nested D) hr (by omega) (by omega) ((a.U.wheel i).sub j m)
  exact o.mid_core (a.nested D) hr (by omega) (by omega) j m

omit [Fintype V] in
/-- The last row and the bare rim are joined in the ring off all earlier
rows, except possibly the first row, whose cut is never used. -/
theorem outer_part (a : Active E T Z M n d) :
    ∃ A : Set V, A ⊆ a.K ∧ (a.P.induce A).Connected ∧ nodes (a.U.wheel d).rim ⊆ A ∧
      nodes M ⊆ A ∧ ∀ i, 1 ≤ i → i < d → Disjoint A (nodes (a.U.wheel i).rim) := by
  obtain ⟨B,sub,conn,⟨x,hx,hd⟩,⟨y,hy,hB⟩,off⟩ := a.crossing.bridge
  have row := (a.U.wheel d).circuit
  have rim := a.ring.swap.circuit
  have first := induce_union_connected row.connected.preconnected conn.preconnected ⟨x,hd,hx⟩
  have all := induce_union_connected first.preconnected rim.connected.preconnected
    ⟨y,.inr hB,hy⟩
  refine ⟨_,?_,all,Set.subset_union_left.trans Set.subset_union_left,Set.subset_union_right,?_⟩
  · refine Set.union_subset (Set.union_subset ?_ sub) a.ring.swap.inside
    intro z hz
    obtain ⟨_,_,_,k⟩ := row.adjacent hz
    exact a.casing.ends (row.edge k)
  intro i hi id
  exact Set.disjoint_union_left.mpr ⟨Set.disjoint_union_left.mpr
    ⟨a.U.apart d le_rfl i id.le (by omega),off i id⟩,
    (Set.disjoint_union_right.mp (a.crossing.later i hi id.le)).2.symm⟩

/-- The columns of any channel U which agrees with the ring of a' on its
rows meet the society of a' only beyond the current row. This holds for
every rotation of a'. Beyond the last row of a' we need the sets `far`. -/
theorem tail_core (a' : Active E' T' Z' M' m δ) {U : Channel P n d} {f : Fin m → Fin n}
    (mid : ∀ i < δ, ∀ j, a'.U.mid i j = U.mid (c+i) (f j))
    (blocks : ∀ i < δ, ∀ j, nodes ((U.wheel (c+i)).block (f j)) ⊆ nodes (a'.U.wheel i).rim)
    (far : ∀ j, ∃ A : Set V, (a'.P.induce A).Connected ∧
      T' ∩ U.privatePath (c+δ) e (f j) ⊆ A ∧ a'.U.stop (δ-1) j ∈ A ∧
      ∀ i, 1 ≤ i → i < δ → Disjoint A (nodes (a'.U.wheel i).rim))
    {r : ℕ} (hr : 1 ≤ r) (rδ : r < δ) {D' : Rotation a'.P}
    {l' : Halo (internal E' T') Z' a'.K (nodes a'.L) D' (a'.U.wheel r).rim}
    (v : Oriented a'.U r l') (j : Fin m) :
    Disjoint (U.privatePath (c+r) e (f j)) (T' ∩ l'.coreᶜ) := by
  refine Set.disjoint_left.mpr fun x hx ⟨ht,no⟩ => no ?_
  -- Either x lies on a common row or column piece, or beyond the last row.
  have split : x ∈ U.privatePath (c+δ) e (f j) ∨
      ∃ i, r ≤ i ∧ i < δ ∧ x ∈ U.sectionAt (c+i) (f j) := by
    rcases hx with rfl|⟨s,lo,up,m⟩
    · exact .inl (.inl rfl)
    by_cases big : c+δ ≤ s
    · exact .inl (.inr ⟨s,big,up,m⟩)
    refine .inr ⟨s-c,by omega,by omega,?_⟩
    rwa [show c+(s-c) = s by omega]
  rcases split with m|⟨i,ri,iδ,m|m⟩
  · -- The connected set starts beyond the cut and never meets its circuit.
    obtain ⟨A,conn,all,last,off⟩ := far j
    refine (l'.stay_core a'.robust conn (off r hr rδ) last ?_).1 (all ⟨ht,m⟩)
    exact v.behind (a'.nested D') hr rδ.le le_rfl (a'.U.stop_rim (by omega) le_rfl j)
  · exact v.behind (a'.nested D') hr ri iδ.le (blocks i iδ j m)
  refine v.mid_core (a'.nested D') hr ri iδ j ?_
  rwa [mid i iδ j]

end Active

variable {a : Active E T Z M n d} {D : Column.Rotation a.P}
  {h : Halo (internal E T) Z a.K (nodes a.L) D (a.U.wheel c).rim}
  {l : Halo (internal E T) Z a.K (nodes a.L) D (a.U.wheel e).rim}

/-- A ring on rows c to c+δ of the parent is a child. The connected sets
beyond its last row may meet its first row. -/
theorem Inside.of_outer {a' : Active E' T' Z' M' m δ} {f : Fin m → Fin n}
    (u : a.Cuts D) (o : Oriented a.U c h) (v : Oriented a.U e l)
    (hc : 1 ≤ c) (pos : 0 < δ) (room : c+δ < e) (ed : e < d) (core : h.core ⊆ K)
    (sub : T' ⊆ K) (edges : internal E' T' ≤ F) (out : Disjoint T' l.core)
    (order : ∃ w, StrictMono (clock w ∘ f))
    (start : ∀ i < δ, ∀ j, a'.U.start i j = a.U.start (c+i) (f j))
    (stop : ∀ i < δ, ∀ j, a'.U.stop i j = a.U.stop (c+i) (f j))
    (mid : ∀ i < δ, ∀ j, a'.U.mid i j = a.U.mid (c+i) (f j))
    (blocks : ∀ i < δ, ∀ j,
      nodes ((a.U.wheel (c+i)).block (f j)) ⊆ nodes (a'.U.wheel i).rim)
    (far : ∀ j, ∃ A : Set V, (a'.P.induce A).Connected ∧
      T' ∩ a.U.privatePath (c+δ) e (f j) ⊆ A ∧ a'.U.stop (δ-1) j ∈ A ∧
      ∀ i, 1 ≤ i → i < δ → Disjoint A (nodes (a'.U.wheel i).rim)) :
    Inside a a' f c e F K l := by
  have deep : l.core ⊆ K := (a.core_mono u v o hc (by omega) ed).trans core
  refine ⟨room,sub,edges,order,start,stop,mid,?_,?_,?_,?_⟩
  · rintro x (m|m) k
    · exact Set.disjoint_left.mp out m k
    exact m.2 (deep k)
  · rintro _ ⟨j,rfl⟩
    exact deep (l.rim (a.U.stop_rim (by omega) ed.le j))
  · exact fun j => (a.private_core o hc (b := c+1) (by omega) (by omega) ed.le (f j)).trans core
  exact fun r hr rδ _ _ w => a'.tail_core mid blocks far hr rδ w

/-- A returned ring which reuses the parent's rows from c on. -/
theorem Inside.of_ring {a' : Active E' T' Z' M' m δ} {f : Fin m → Fin n}
    (u : a.Cuts D) (o : Oriented a.U c h) (v : Oriented a.U e l)
    (hc : 1 ≤ c) (pos : 0 < δ) (room : c+δ < e) (ed : e < d) (core : h.core ⊆ K)
    (sub : T' ⊆ K) (edges : internal E' T' ≤ F) (out : Disjoint T' l.core)
    (order : ∃ w, StrictMono (clock w ∘ f))
    (start : ∀ i < δ, ∀ j, a'.U.start i j = a.U.start (c+i) (f j))
    (stop : ∀ i < δ, ∀ j, a'.U.stop i j = a.U.stop (c+i) (f j))
    (mid : ∀ i < δ, ∀ j, a'.U.mid i j = a.U.mid (c+i) (f j))
    (blocks : ∀ i ≤ δ, ∀ j,
      nodes ((a.U.wheel (c+i)).block (f j)) ⊆ nodes (a'.U.wheel i).rim)
    (far : ∀ j, ∃ A : Set V, (a'.P.induce A).Connected ∧
      T' ∩ a.U.privatePath (c+δ) e (f j) ⊆ A ∧ a'.U.stop (δ-1) j ∈ A ∧
      ∀ i < δ, Disjoint A (nodes (a'.U.wheel i).rim)) :
    Inside a a' f c e F K l :=
  Inside.of_outer u o v hc pos room ed core sub edges out order start stop mid
    (fun i hi => blocks i hi.le) fun j =>
      let ⟨A,conn,all,last,off⟩ := far j
      ⟨A,conn,all,last,fun i _ => off i⟩

#print axioms Active.private_core
#print axioms Active.outer_part
#print axioms Active.tail_core
#print axioms Inside.of_outer
#print axioms Inside.of_ring
end GNRS.Tiles
