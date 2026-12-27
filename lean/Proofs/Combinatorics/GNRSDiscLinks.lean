import Proofs.Combinatorics.GNRSDiscStable

/-!
# Trimming a cross down to links

An alternating pair of connected sets can touch the rim many times.
Between the two marked terminals of one set, record the first transition
across the arcs determined by the two other terminals. This provides a
link with no extra rim contacts. Repeating for the second set is justified
by the fact that the first set's new terminals still alternate.
-/

noncomputable section
namespace GNRS.Disc
open SimpleGraph Set List

variable {V : Type*} {G : SimpleGraph V} {S A R X Y : Set V} {a b c d x y z : V}
  {L : List V}

/-- Extend an interior segment by one edge, retaining only the set
of interior vertices. -/
lemma Link.step (p : Link G S x y) (hy : y ∈ S) (e : G.Adj y z) : Link G S x z := by
  rcases p with u | ⟨D,s,w⟩
  · exact .inr ⟨{y}, singleton_subset_iff.mpr hy, point G y, ⟨y,rfl,u⟩, ⟨y,rfl,e.symm⟩⟩
  obtain ⟨v,hv,xv⟩ := w.left
  obtain ⟨u,hu,yu⟩ := w.right
  exact .inr ⟨insert y D, insert_subset hy s, insert_connected w.conn hu yu,
    ⟨v,.inr hv,xv⟩, ⟨y,.inl rfl,e.symm⟩⟩

/-- Find one consecutive transition in the boundary trace of a path. -/
lemma transition (conn : (G.induce A).Connected) (start : x ∈ A ∩ X)
    (stop : y ∈ A ∩ Y) (apart : Disjoint X Y) (cover : A ∩ R ⊆ X ∪ Y) :
    ∃ u ∈ A ∩ X, ∃ v ∈ A ∩ Y, Link G (A \ R) u v := by
  by_contra! bad
  let P (z : V) := z ∈ X ∨ (z ∉ R ∧ ∃ u ∈ A ∩ X, Link G (A \ R) u z)
  have carry (z) (hz : z ∈ A) (hy : z ∈ Y) : ¬ P z := by
    rintro (h | ⟨_,u,hu,l⟩)
    · exact Set.disjoint_left.mp apart h hy
    · exact bad u hu z ⟨hz, hy⟩ l
  apply carry y stop.1 stop.2
  apply propagate conn start.1 (.inl start.2) _ stop.1
  intro u hu v hv e state
  by_cases vx : v ∈ X
  · exact .inl vx
  have link : ∃ a ∈ A ∩ X, Link G (A \ R) a v := by
    rcases state with h | ⟨off,a,ha,p⟩
    · exact ⟨u,⟨hu,h⟩,.inl e⟩
    · exact ⟨a,ha,p.step ⟨hu,off⟩ e⟩
  refine .inr ⟨?_,link⟩
  intro vr
  obtain ⟨a,ha,p⟩ := link
  exact bad a ha v ⟨hv,(cover ⟨hv,vr⟩).resolve_left vx⟩ p

/-- Cut the list at b and d. -/
lemma arcs (order : [a,b,c,d] <+ L) :
    ∃ l m r, L = l ++ b :: (m ++ d :: r) ∧ a ∈ l ∧ c ∈ m := by
  obtain ⟨l,t,rfl,al,h⟩ := marked (X := [a]) (Y := [c,d]) order
  obtain ⟨m,r,rfl,cm,_⟩ := marked (X := [c]) (Y := []) (y := d) h
  exact ⟨l,m,r,rfl,List.singleton_sublist.mp al,List.singleton_sublist.mp cm⟩

lemma choose_link (order : [a,b,c,d] <+ L) (nd : L.Nodup)
    (conn : (G.induce A).Connected) (ha : a ∈ A) (hc : c ∈ A) (nb : b ∉ A) (nd' : d ∉ A) :
    ∃ x ∈ A, ∃ z ∈ A, Link G (A \ nodes L) x z ∧
      ([x,b,z,d] <+ L ∨ [b,z,d,x] <+ L) := by
  obtain ⟨l,m,r,rfl,al,cm⟩ := arcs order
  let X := nodes l ∪ nodes r
  have apart : Disjoint X (nodes m) := by
    have t := (List.nodup_cons.mp (nd.sublist (List.sublist_append_right ..))).2
    rw [Set.disjoint_left]
    rintro v (vl | vr) vm
    · exact nd.disjoint vl (List.mem_cons.mpr (.inr (List.mem_append.mpr (.inl vm))))
    · exact t.disjoint vm (List.mem_cons.mpr (.inr vr))
  have cover : A ∩ nodes (l ++ b :: (m ++ d :: r)) ⊆ X ∪ nodes m := by
    rintro v ⟨va,vm⟩
    simp only [mem_nodes, List.mem_append, List.mem_cons] at vm
    rcases vm with vl | rfl | vm | rfl | vr
    · exact .inl (.inl vl)
    · exact (nb va).elim
    · exact .inr vm
    · exact (nd' va).elim
    · exact .inl (.inr vr)
  obtain ⟨x,⟨ax,hx⟩,z,⟨az,hz⟩,p⟩ :=
    transition (X := X) (Y := nodes m) conn ⟨ha,.inl al⟩ ⟨hc,cm⟩ apart cover
  refine ⟨x,ax,z,az,p,?_⟩
  rcases hx with xl | xr
  · exact .inl ((List.singleton_sublist.mpr xl).append
      (((List.singleton_sublist.mpr hz).append
        (List.singleton_sublist.mpr (show d ∈ d :: r by simp))).cons_cons _))
  · exact .inr (List.sublist_append_of_sublist_right
      (((List.singleton_sublist.mpr hz).append
        ((List.singleton_sublist.mpr xr).cons_cons _)).cons_cons _))

#print axioms Link.step
#print axioms transition
#print axioms arcs
#print axioms choose_link
end GNRS.Disc
