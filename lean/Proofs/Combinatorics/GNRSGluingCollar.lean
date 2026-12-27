import Proofs.Combinatorics.GNRSSurgeryShapeStages

/-!
# Cutting a compressed cell at a row

The first strip compresses only the part of the cell inside one row. All
circuits from that row outward are kept. We show that every later row
still bounds a collar in the compressed cell, and that the graph inside
the row is the compression of the old graph inside the row. A completed
edge comes from a dropped piece. That piece misses the kept disk, so it
lies inside the row together with both ends of the edge.
-/

noncomputable section
open scoped Classical
namespace GNRS.Tiles
open SimpleGraph Disc Column Depth Depth.Surface Round Flat Steiner

universe u
variable {V : Type u} {E F P Q : SimpleGraph V} {M N : List V} {T W K C J : Set V}
  {x y : V}

/-- The graph inside the cut is compressed in the same way. -/
abbrev inner (F : SimpleGraph V) (T W K J : Set V) : SimpleGraph V :=
  pressed F (T ∩ J) W (K ∩ J)

theorem pressed_ends (e : (pressed E T W K).Adj x y) : x ∈ K ∧ y ∈ K := e.2

/-- A step of the cell from a vertex off the kept disk stays inside. -/
theorem collar_outward (b : Collar E T M P C N F (T ∩ J)) (hx : x ∈ T) (hy : y ∈ T)
    (off : y ∉ C) (e : E.Adj x y) : (x ∈ T ∩ J) ∧ (y ∈ T ∩ J) ∧ F.Adj x y := by
  rcases b.edges x hx y hy e with p | p
  · exact (off (b.ring.ends p.symm)).elim
  exact p

theorem inner_le (le : F ≤ E) : inner F T W K J ≤ pressed E T W K := by
  rintro x y ⟨⟨ne,link⟩,hx,hy⟩
  refine ⟨⟨ne,?_⟩,hx.1,hy.1⟩
  rcases link with e | ⟨A,sA,b⟩
  · exact .inl ⟨le e.1,⟨e.2.1.1.1,e.2.1.2⟩,⟨e.2.2.1.1,e.2.2.2⟩⟩
  have up : internal F ((T ∩ J) \ W) ≤ internal E (T \ W) := fun _ _ e =>
    ⟨le e.1,⟨e.2.1.1.1,e.2.1.2⟩,⟨e.2.2.1.1,e.2.2.2⟩⟩
  refine .inr ⟨A,fun z m => ⟨(sA m).1.1,fun k => (sA m).2 ⟨k,(sA m).1.2⟩⟩,?_,?_,?_⟩
  · exact b.conn.mono fun _ _ e => up e
  · obtain ⟨u,m,e⟩ := b.left
    exact ⟨u,m,up e⟩
  obtain ⟨u,m,e⟩ := b.right
  exact ⟨u,m,up e⟩

/-- A collar of the old cell is a collar of the compressed cell, when
all its vertices are kept. -/
theorem collar_press (b : Collar E T M P C N F (T ∩ J)) (sub : K ⊆ T) (core : C ⊆ K) :
    Collar (pressed E T W K) K M P C N (inner F T W K J) (K ∩ J) where
  ring := b.ring
  cover := by
    apply Set.Subset.antisymm
    · exact Set.union_subset core Set.inter_subset_left
    intro z m
    rcases b.cover.symm.subset (sub m) with c | c
    · exact .inl c
    exact .inr ⟨m,c.2⟩
  meet := by
    rw [← b.meet]
    ext z
    exact ⟨fun h => ⟨h.1,sub (core h.1),h.2.2⟩,fun h => ⟨h.1,core h.1,h.2.2⟩⟩
  edges := by
    rintro x hx y hy ⟨⟨ne,link⟩,-,-⟩
    rcases link with e | ⟨A,sA,body⟩
    · rcases b.edges x (sub hx) y (sub hy) e.1 with p | p
      · exact .inl p
      refine .inr ⟨⟨hx,p.1.2⟩,⟨hy,p.2.1.2⟩,⟨ne,.inl ?_⟩,
        ⟨hx,p.1.2⟩,⟨hy,p.2.1.2⟩⟩
      exact ⟨p.2.2,⟨p.1,e.2.1.2⟩,⟨p.2.1,e.2.2.2⟩⟩
    have live := body_live body
    -- The dropped piece misses the kept disk.
    have off : ∀ z ∈ A, z ∉ C := fun z m c => (sA m).2 (core c)
    have step : ∀ {u v}, u ∈ T → v ∈ A → (internal E (T \ W)).Adj u v →
        (internal F ((T ∩ J) \ W)).Adj u v := by
      intro u v hu hv e
      obtain ⟨p,q,r⟩ := collar_outward b hu (live hv).1 (off v hv) e.1
      exact ⟨r,⟨p,e.2.1.2⟩,⟨q,e.2.2.2⟩⟩
    obtain ⟨u,hu,eu⟩ := body.left
    obtain ⟨v,hv,ev⟩ := body.right
    have fu := step (sub hx) hu eu
    have fv := step (sub hy) hv ev
    have inJ : ∀ z ∈ A, z ∈ T ∩ J := by
      intro z m
      by_cases eq : z = u
      · exact eq ▸ fu.2.2.1
      have ne : (⟨z,m⟩ : A) ≠ ⟨u,hu⟩ := fun h => eq (congrArg Subtype.val h)
      have : Nontrivial A := ⟨_,_,ne⟩
      obtain ⟨w,e⟩ := body.conn.preconnected.exists_adj_of_nontrivial ⟨z,m⟩
      exact (step (live m).1 w.2 e).2.1.1
    refine .inr ⟨⟨hx,fu.2.1.1.2⟩,⟨hy,fv.2.1.1.2⟩,⟨ne,.inr ⟨A,?_,?_,⟨u,hu,fu⟩,
      ⟨v,hv,fv⟩⟩⟩,⟨hx,fu.2.1.1.2⟩,⟨hy,fv.2.1.1.2⟩⟩
    · exact fun z m => ⟨inJ z m,fun k => (sA m).2 k.1⟩
    exact body.conn.mono fun p q e => step (live p.2).1 q.2 e

section Active
variable [Fintype V] {G : SimpleGraph V} {Z : Set V} {n d r c : ℕ}
  {a : Active E T Z M n d} {D : Rotation a.P}

/-- Later rows have smaller disks. -/
theorem core_mono {h : Halo (internal E T) Z a.K (nodes a.L) D (a.U.wheel c).rim}
    {l : Halo (internal E T) Z a.K (nodes a.L) D (a.U.wheel r).rim}
    (u : a.Cuts D) (o : Oriented a.U c h) (v : Oriented a.U r l)
    (hc : 1 ≤ c) (cr : c < r) (rd : r ≤ d) : l.core ⊆ h.core :=
  fun _ m => (v.strict u.nest o hc cr rd m).1

/-- The collar of a compressed cell at every row from which on nothing
has been dropped. -/
theorem Active.Cuts.pressed_collar (u : a.Cuts D) (tr : Shrink E T W K)
    (ok : Narrow G E T Z) (hr : 0 < r) (rd : r < d)
    (l : Halo (internal E T) Z a.K (nodes a.L) D (a.U.wheel r).rim) (core : l.core ⊆ K) :
    Collar (pressed E T W K) K M (l.sheet a.robust).graph l.core (a.U.wheel r).rim
      (inner l.rest T W K l.society) (K ∩ l.society) :=
  collar_press (a.collar l u hr rd ok) tr.sub core

theorem Active.inner_le
    (l : Halo (internal E T) Z a.K (nodes a.L) D (a.U.wheel r).rim) :
    inner l.rest T W K l.society ≤ pressed E T W K :=
  Tiles.inner_le fun _ _ e => ((a.rest_le l) e).1

end Active

#print axioms inner_le
#print axioms collar_press
#print axioms core_mono
#print axioms Active.Cuts.pressed_collar
#print axioms Active.inner_le
end GNRS.Tiles
