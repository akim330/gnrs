import Proofs.Combinatorics.GNRSFlatPerimeter

/-!
# Adding the spokes to the perimeter branches

Only the outermost ring is enlarged. Every vertex belonging to two
putative branches determines a single pair of mesh coordinates, and
the location tests show that the two branch labels must coincide.
-/

namespace GNRS.Flat.Spokes
open SimpleGraph Disc Set

variable {V : Type*} {G : SimpleGraph V} {w h m n x y : ℕ}
  {M : Mesh G w h} {D : Set V} {g : Fin m → V} (A : Spokes M D g x y n)

/-- Only the first ring is joined to the ports. -/
def branch (i j : Fin n) := A.rim i j ∪ {z | i = A.first ∧ z ∈ A.path j}

theorem sub (i j : Fin n) : A.rim i j ⊆ A.branch i j := Set.subset_union_left

theorem leads_to (j : Fin n) : g (A.port j) ∈ A.branch A.first j :=
  .inr ⟨rfl,A.leads j⟩

theorem branch_inside (i j : Fin n) : A.branch i j ⊆ D := by
  rintro z (hz | ⟨_,hz⟩)
  · exact (A.rim_inside _ _ hz).1
  exact A.inside _ hz

theorem deep (i j : Fin n) (hi : 0 < i.val) : Disjoint (A.branch i j) (range g) := by
  apply Set.disjoint_left.mpr
  rintro z (hz | ⟨rfl,_⟩)
  · exact (A.rim_inside _ _ hz).2
  exact (Nat.lt_irrefl 0 hi).elim

theorem branch_conn (i j : Fin n) : (G.induce (A.branch i j)).Connected := by
  by_cases eq : i = A.first
  · subst i
    have same : A.branch A.first j = A.rim A.first j ∪ A.path j := by
      ext
      simp [branch]
    rw [same]
    obtain ⟨v,hv,hit⟩ := A.hit j
    have eq : A.t A.first = y := rfl
    have h := A.center A.first j
    rw [eq] at h
    exact induce_union_connected (A.rim_conn _ _).preconnected (A.conn j).preconnected
      ⟨v,h hv,hit⟩
  have same : A.branch i j = A.rim i j := by ext; simp [branch,eq]
  rw [same]
  exact A.rim_conn _ _

/-- A coordinate on the spoke has the column of its branch and lies
above or on the top side of the outermost ring. -/
private def Place (i j : Fin n) (u v : ℕ) :=
  A.On i j u v ∨ (i = A.first ∧ u = A.col j ∧ v ≤ y)

private theorem coords {i j : Fin n} {z} (hz : z ∈ A.branch i j) :
    ∃ u v, u < w ∧ v < h ∧ z ∈ M.cell u v ∧ A.Place i j u v := by
  rcases hz with h | ⟨eq,h⟩
  · obtain ⟨u,v,cell,loc⟩ := A.locate h
    exact ⟨u,v,loc.valid.1,loc.valid.2,cell,.inl loc⟩
  obtain ⟨u,v,a,b,c,d,cell⟩ := A.bound j h
  have := A.cols i j
  have := A.rows i
  exact ⟨u,v,by omega,by omega,cell,.inr ⟨eq,by omega,d⟩⟩

private theorem unique_label {i j k l : Fin n} {u v : ℕ}
    (loc : A.Place i j u v) (other : A.Place k l u v) : i = k ∧ j = l := by
  rcases loc with loc | ⟨rfl,rfl,h⟩
  · rcases other with other | ⟨rfl,rfl,h⟩
    · exact loc.unique other
    exact loc.ray h
  rcases other with other | ⟨rfl,eq,_⟩
  · exact ⟨(other.ray h).1.symm,(other.ray h).2.symm⟩
  exact ⟨rfl,A.inc.injective eq⟩

theorem branch_dis (i j k l : Fin n) (ne : i ≠ k ∨ j ≠ l) :
    Disjoint (A.branch i j) (A.branch k l) := by
  apply Set.disjoint_left.mpr
  intro z h h'
  obtain ⟨u,v,uw,vh,hz,loc⟩ := A.coords h
  obtain ⟨a,b,aw,bh,ha,other⟩ := A.coords h'
  obtain ⟨rfl,rfl⟩ := M.unique uw vh aw bh hz ha
  have eq := A.unique_label loc other
  exact ne.elim (fun e => e eq.1) (fun e => e eq.2)

#print axioms leads_to
#print axioms deep
#print axioms branch_conn
#print axioms branch_dis

end GNRS.Flat.Spokes
