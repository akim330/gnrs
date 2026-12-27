import Proofs.Combinatorics.GNRSOpeningEdges
import Proofs.Combinatorics.GNRSSurgeryShapeTwin

/-!
# A deleted vertex joins the two rings

The first strip remembers a path through each deleted vertex p, from
one gap of the rim to the other. All its other vertices are kept, lie
inside row c and are off the strip. So they belong to the remaining
society, which meets the two rings only in their near rims. An edge of
the path away from p has an end strictly inside row c, since only the
two ends of the path lie on that row. Hence it is an edge of the common
graph of the two rings.
-/

noncomputable section
open scoped Classical
namespace GNRS.Tiles
open SimpleGraph List Disc Column Depth Depth.Surface Round Flat Flat.Channel Flat.Channel.Fan
open Steiner Bend Strip Function

universe u
variable {V : Type u} [Fintype V] {G E : SimpleGraph V} {M : List V} {T Z W K : Set V}
  {n d c b k room m z δ : ℕ} {a : Active E T Z M n d} {D : Column.Rotation a.P}
  {h : Halo (internal E T) Z a.K (nodes a.L) D (a.U.wheel c).rim}
  {g : Halo (internal E T) Z a.K (nodes a.L) D (a.U.wheel b).rim}

omit [Fintype V] in
/-- A line on which the first vertex is followed by the last has no other vertex. -/
theorem line_short {P : SimpleGraph V} {x y : V} {Q A B : List V} (l : Line P x y Q)
    (e : Q = A ++ x :: y :: B) : Q = [x,y] := by
  obtain ⟨S,hS⟩ := l.first
  obtain ⟨R,hR⟩ := l.last
  have nd := l.nd
  have hA : A = [] := by
    cases A with
    | nil => rfl
    | cons t A =>
      have q := hS.symm.trans e
      obtain ⟨rfl,-⟩ := List.cons.inj q
      rw [e] at nd
      exact ((nodup_cons.mp nd).1 (by simp)).elim
  have hB : B = [] := by
    rcases eq_nil_or_concat B with r | ⟨B',t,r⟩
    · exact r
    rw [concat_eq_append] at r
    have q : R ++ [y] = (A ++ x :: y :: B') ++ [t] := by
      rw [← hR,e,r]; simp
    have f : y = t := by simpa using (append_inj' q rfl).2
    rw [e,r,← f] at nd
    simp [nodup_append] at nd
  rw [e,hA,hB]
  rfl

/-- The near rims of the rings lie on row c or on the strip. -/
theorem Extract.near_cases (x : Extract a h W K true k room) {v : V}
    (m : v ∈ nodes (Crest.nearOut x) ∪ nodes (Crest.nearIn x)) :
    v ∈ nodes (a.U.wheel c).rim ∨ v ∈ x.rung.T := by
  have side : v ∈ Depth.Strip.four x.rung.box.a x.rung.box.U x.rung.box.b x.rung.X
      x.rung.box.c x.rung.box.O x.rung.box.r x.rung.Y → v ∈ x.rung.T :=
    fun q => x.rung.ladder.frame.inside q
  have rim : v ∈ nodes (Depth.Strip.four x.rung.box.a x.rung.box.U x.rung.box.b x.A
      x.rung.box.c x.rung.box.O x.rung.box.r x.A') → v ∈ nodes (a.U.wheel c).rim :=
    fun q => x.same.vertices.symm.subset q
  simp only [Crest.nearOut,Crest.nearIn,Depth.Strip.two,Depth.Strip.four,Set.mem_union,
    mem_nodes,mem_cons,mem_append,mem_reverse] at m side rim ⊢
  tauto

namespace Crest
variable {x : Extract a h W K true k room} {s : Fan.Selection x.w x.l m z (x.l+k+1) δ}
  {F : x.Cut m z} (y : Crest x g s F)

/-- The field bypass of the state with two openings. -/
theorem bypass (ok : Narrow G E T Z) (ro : Ring y.outGraph y.outSet (nearOut x) y.bareOut)
    (ri : Ring y.inGraph y.inSet (nearIn x) y.bareIn) :
    ∀ p ∈ W, ∃ q r Q, Earlier (internal y.graph y.cell)
      (internal y.graph y.cell ⊔ internal E T) p (Z ∪ W) y.outSet y.inSet
      (nodes (nearOut x)) (nodes (nearIn x)) q r Q := by
  intro p hp
  obtain ⟨q,hq,r,hr,Q,line,pQ,sub,rim,off⟩ := x.bypass rfl p hp
  have paid {v} (vK : v ∈ K) : v ∉ W := Set.disjoint_left.mp x.trim.off vK
  have pK : p ∉ K := fun f => paid f hp
  have ends : q ∈ (a.U.wheel c).rim ∧ r ∈ (a.U.wheel c).rim :=
    ⟨(rim.symm.subset (.inl rfl)).2,(rim.symm.subset (.inr rfl)).2⟩
  have qp : p ≠ q := fun e => pK (x.core (h.rim (e ▸ ends.1)))
  have rp : p ≠ r := fun e => pK (x.core (h.rim (e ▸ ends.2)))
  -- The two gaps are disjoint, so the path has two ends.
  have qr : q ≠ r := by
    rintro rfl
    have nd := x.same.simple (a.U.wheel c).neat
    simp only [Extract.ring,Depth.Strip.four,nodup_cons,nodup_append',mem_append,mem_cons] at nd
    have := nd.2.2.1.2
    simp only [disjoint_cons_right,disjoint_append_right] at this
    exact this.2.2.2.2.2 hq hr
  have live {v} (m : v ∈ Q) : v ∉ Z := by
    obtain ⟨w,e⟩ := Extract.line_live line qr m
    exact (ok v e.2.1 w e.2.2 e.1).2.1
  -- Every vertex but p is in the remaining society.
  have stay {v} (m : v ∈ Q) (ne : v ≠ p) : v ∈ (K ∩ h.society) \ x.rung.T :=
    ⟨(sub m).resolve_left ne,Set.disjoint_left.mp off m⟩
  have inn {v} (m : v ∈ Q) (ne : v ≠ p) : v ∈ rem x := .inl (.inl (stay m ne))
  -- Two consecutive vertices on row c would be the two ends of a path without p.
  have real : Q.IsChain (fun v w => v = p ∨ w = p ∨ (internal y.graph y.cell).Adj v w) := by
    apply List.isChain_iff_forall_rel_of_append_cons_cons.mpr
    intro v w A B e
    by_cases vp : v = p
    · exact .inl vp
    by_cases wp : w = p
    · exact .inr (.inl wp)
    have mv : v ∈ Q := by simp [e]
    have mw : w ∈ Q := by simp [e]
    have adj := List.isChain_iff_forall_rel_of_append_cons_cons.mp line.chain e
    have sv := stay mv vp
    have sw := stay mw wp
    have out : v ∉ h.core ∨ w ∉ h.core := by
      by_contra f
      push Not at f
      have rv := rim.subset ⟨mv,Halo.common h ⟨f.1,sv.1.2⟩⟩
      have rw := rim.subset ⟨mw,Halo.common h ⟨f.2,sw.1.2⟩⟩
      have short : ∀ {A B : List V}, Q = A ++ q :: r :: B → False := fun e => by
        have m := line_short line e ▸ pQ
        simp only [mem_cons,not_mem_nil,or_false] at m
        exact m.elim qp rp
      rcases rv with rfl | rfl <;> rcases rw with rfl | rfl
      · exact adj.ne rfl
      · exact short e
      · -- In the opposite order the first vertex would occur twice.
        obtain ⟨A₁,h₁⟩ := line.first
        have nd := line.nd
        rw [e] at nd h₁
        cases A with
        | nil => exact qr (List.cons.inj h₁).1.symm
        | cons t A =>
          have t' : t = w := (List.cons.inj h₁).1
          subst t'
          exact (nodup_cons.mp nd).1 (by simp)
      exact adj.ne rfl
    have re : h.rest.Adj v w := by
      rcases out with f | f
      · exact h.outside_edge f adj (live mv) (live mw)
      exact (h.outside_edge f adj.symm (live mw) (live mv)).symm
    have net : x.net.Adj v w := ⟨torso_edge _
      ⟨re,⟨⟨x.trim.sub sv.1.1,sv.1.2⟩,paid sv.1.1⟩,⟨⟨x.trim.sub sw.1.1,sw.1.2⟩,paid sw.1.1⟩⟩,
      sv.1,sw.1⟩
    exact .inr (.inr ⟨.inl (.inl ⟨net,inn mv vp,inn mw wp⟩),
      .inl (.inl (inn mv vp)),.inl (.inl (inn mw wp))⟩)
  have back : Earlier (internal y.graph y.cell) (internal y.graph y.cell ⊔ internal E T) p
      (Z ∪ W) y.inSet y.outSet (nodes (nearIn x)) (nodes (nearOut x)) q r Q := by
    refine ⟨by simp [Depth.Strip.two,hq],by simp [Depth.Strip.two,hr],
      ⟨line.first,line.last,line.chain.imp fun _ _ e => .inr e,line.nd⟩,?_,?_,real⟩
    · apply Set.Subset.antisymm
      · rintro v ⟨m,f⟩
        by_contra ne
        exact f.elim (live m) (paid (stay m ne).1.1)
      rintro v rfl
      exact ⟨pQ,.inr hp⟩
    rw [Set.disjoint_left]
    rintro v ⟨m,ne⟩ f
    have cell : v ∈ y.cell := f.elim .inr fun f => .inl (.inr f)
    by_cases vp : v = p
    · exact pK (vp ▸ y.cell_sub ro ri cell)
    have near : v ∈ nodes (nearOut x) ∪ nodes (nearIn x) := f.elim
      (fun f => .inr ((y.rem_in ro ri).subset ⟨inn m vp,f⟩))
      (fun f => .inl ((y.rem_out ro ri).subset ⟨inn m vp,f⟩))
    exact (x.near_cases near).elim (fun t => ne (rim.subset ⟨m,t⟩)) (stay m vp).2
  exact ⟨r,q,Q.reverse,back.reverse⟩

end Crest

#print axioms line_short
#print axioms Extract.near_cases
#print axioms Crest.bypass
end GNRS.Tiles
