import Proofs.Combinatorics.GNRSDiscInherit
import Mathlib.Data.List.Cycle

/-!
# Choosing the two ends of the split

A rim is recorded by a cyclic listing with no repeated vertices. A
chord of the rim, or a component in the interior with four neighbors,
supplies two ends with a vertex on each of the intervening open arcs.
In the absence of such a choice, only the polygon remains.
-/

noncomputable section
namespace GNRS.Disc
open SimpleGraph Set List

variable {V : Type*} {G : SimpleGraph V} {S : Set V} {a c x y : V}
  {L M W O : List V}

/-- Successor in a cyclic list. Singleton rims have no steps. -/
def Next (L : List V) (x y : V) : Prop := ∃ T, L ~r (x :: y :: T)

lemma Next.open_arc (l r : List V) (x y : V) : Next (l ++ x :: y :: r) x y :=
  ⟨r ++ l, List.isRotated_append⟩

lemma Next.close_arc (T : List V) (x y : V) : Next (y :: (T ++ [x])) x y := by
  refine ⟨T,?_⟩
  simpa using (List.isRotated_append (l := y :: T) (l' := [x]))

lemma rotated_nodes (h : L ~r M) : nodes L = nodes M := by
  ext x
  exact h.mem_iff

lemma Clear.rotated (h : Clear G S L) (e : L ~r M) : Clear G S M := by
  obtain ⟨n, k, rfl⟩ := List.isRotated_iff_mod.mp e
  rw [List.rotate_eq_drop_append_take k]
  apply Clear.rotate
  rwa [List.take_append_drop]

/-- The induction hypotheses on an arbitrary piece of the original graph. -/
structure Frame (G : SimpleGraph V) (S : Set V) (L : List V) : Prop where
  nd : L.Nodup
  inside : nodes L ⊆ S
  clear : Clear G S L
  robust : Robust G S (nodes L)

lemma Frame.rotate (h : Frame G S L) (e : L ~r M) : Frame G S M :=
  ⟨e.nodup_iff.mp h.nd, by rw [← rotated_nodes e]; exact h.inside,
    h.clear.rotated e, by rw [← rotated_nodes e]; exact h.robust⟩

/-- A cyclic choice of two ends and a connection avoiding the
remaining marks. Both open arcs are nonempty. -/
def Choice (G : SimpleGraph V) (S : Set V) (L : List V) : Prop :=
  ∃ a c W O, L ~r (a :: (W ++ c :: O)) ∧ W ≠ [] ∧ O ≠ [] ∧
    Via G (S \ (nodes W ∪ nodes O)) a c

/-- Separating vertices on two nonempty open arcs is enough for a
choice if the ends have a link with no further boundary contacts. -/
lemma Frame.choose (h : Frame G S L) (eq : L ~r (a :: (W ++ c :: O)))
    (nw : W ≠ []) (no : O ≠ []) (link : Link G (S \ nodes L) a c) :
    Choice G S L := by
  refine ⟨a,c,W,O,eq,nw,no,?_⟩
  have f := h.rotate eq
  have nd := f.nd
  simp only [List.nodup_cons, List.mem_append, List.mem_cons, List.nodup_append',
    not_or] at nd
  have sa : a ∈ S := f.inside (by simp)
  have sc : c ∈ S := f.inside (by simp)
  have inner : nodes W ∪ nodes O ⊆ nodes L := by
    rw [rotated_nodes eq]
    rintro v (vw|vo)
    · exact List.mem_cons.mpr (.inr (List.mem_append.mpr (.inl vw)))
    · exact List.mem_cons.mpr (.inr (List.mem_append.mpr
        (.inr (List.mem_cons.mpr (.inr vo)))))
  refine (link.mono (sdiff_subset_sdiff_right inner)).via ⟨sa,?_⟩ ⟨sc,?_⟩
  · exact fun m => m.elim nd.1.1 nd.1.2.2
  · exact fun m => m.elim (fun cw => nd.2.2.2 cw List.mem_cons_self) nd.2.2.1.1

lemma Frame.choose_four (h : Frame G S L) (order : [a,x,c,y] <+ L)
    (link : Link G (S \ nodes L) a c) : Choice G S L := by
  obtain ⟨l,r,rfl,_,o⟩ := marked (X := []) (y := a) (Y := [x,c,y]) order
  obtain ⟨w,t,rfl,xw,yt⟩ := mark_middle o
  refine h.choose (a := a) (c := c) (W := w) (O := t ++ l) ?_
    (List.ne_nil_of_mem xw) (List.ne_nil_of_mem (List.mem_append.mpr (.inl yt))) link
  simpa using (List.isRotated_append (l := l) (l' := a :: (w ++ c :: t)))

lemma Frame.choose_edge (h : Frame G S L) (order : [a,c] <+ L) (e : G.Adj a c)
    (off : ¬ Next L a c) (back : ¬ Next L c a) : Choice G S L := by
  obtain ⟨l,r,rfl,_,o⟩ := marked (X := []) (y := a) (Y := [c]) order
  obtain ⟨w,t,rfl⟩ := List.append_of_mem (List.singleton_sublist.mp o)
  refine h.choose (a := a) (c := c) (W := w) (O := t ++ l) ?_ ?_ ?_ (.inl e)
  · simpa using (List.isRotated_append (l := l) (l' := a :: (w ++ c :: t)))
  · rintro rfl
    exact off (Next.open_arc l t a c)
  · intro bad
    obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp bad
    exact back (Next.close_arc w c a)

lemma Frame.choose_interior [Finite V] (h : Frame G S L) (hx : x ∈ S \ nodes L) :
    Choice G S L := by
  let A := part G (S \ nodes L) x
  have sub : A ⊆ S \ nodes L := part_sub G _ _
  have bound := h.robust A sub ⟨x,mem_part G hx⟩
  have rim : ports G (S \ A) A ⊆ nodes L := by
    rintro v ⟨hv,u,hu,e⟩
    exact by_contra fun off => hv.2 (part_closed hu ⟨hv.1,off⟩ e.symm)
  obtain ⟨a,b,c,d,o,ha,_,hc,_⟩ := ordered_four rim bound
  exact h.choose_four o (.inr ⟨A,sub,part_connected G hx,ha.2,hc.2⟩)

/-- The terminal case has no interior vertices and only rim edges. -/
def Polygon (G : SimpleGraph V) (S : Set V) (L : List V) : Prop :=
  S = nodes L ∧ ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → Next L x y ∨ Next L y x

theorem Frame.find [Finite V] (h : Frame G S L) : Polygon G S L ∨ Choice G S L := by
  by_cases k : Choice G S L
  · exact .inr k
  have sub : S ⊆ nodes L := fun _ hx =>
    by_contra fun bad => k (h.choose_interior ⟨hx,bad⟩)
  refine .inl ⟨Set.Subset.antisymm sub h.inside, ?_⟩
  intro x hx y hy e
  by_contra! bad
  rcases pair_or (mem_nodes.mp (sub hx)) (mem_nodes.mp (sub hy)) e.ne with o|o
  · exact k (h.choose_edge o e bad.1 bad.2)
  · exact k (h.choose_edge o e.symm bad.2 bad.1)

#print axioms Next.open_arc
#print axioms Next.close_arc
#print axioms rotated_nodes
#print axioms Clear.rotated
#print axioms Frame.rotate
#print axioms Frame.choose
#print axioms Frame.choose_four
#print axioms Frame.choose_edge
#print axioms Frame.choose_interior
#print axioms Frame.find
end GNRS.Disc
